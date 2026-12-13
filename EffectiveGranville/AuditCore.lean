module

public import Lean

/-! Kernel rechecking and transitive axiom checks for the public results.
The full-environment sweep also inspects private and generated proofs. -/

open Lean
namespace EffectiveGranville.Audit

private meta def permitted := #[`propext, `Classical.choice, `Quot.sound]

private meta def checkProof (env : Environment) (t : TheoremVal) : MetaM Unit := do
  let .ok ty := Lean.Kernel.check env {} t.value | throwError "kernel rejected {t.name}"
  unless Lean.Kernel.isDefEqGuarded env {} ty t.type do throwError "wrong proof type for {t.name}"

/-- Check a theorem against a named proposition or the conclusion of a
conditional theorem after applying the strong Granville inequality. -/
public meta def checkEndpoint (n spec : Name) : MetaM Unit := do
  let env ← getEnv
  let some (.thmInfo t) := env.checked.get.find? n | throwError "missing theorem {n}"
  checkProof env t
  let expected ← match env.checked.get.find? spec with
    | some (.defnInfo _) => pure (mkConst spec)
    | some (.thmInfo _) => do
      let proof := mkApp (mkConst spec) (mkConst `EffectiveGranville.Descent.strong)
      let .ok ty := Lean.Kernel.check env {} proof | throwError "cannot specialize {spec}"
      pure ty
    | _ => throwError "missing specification {spec}"
  unless Lean.Kernel.isDefEqGuarded env {} t.type expected do
    throwError "statement mismatch {n} versus {spec}"
  let axs ← Lean.collectAxioms n
  unless axs == permitted do throwError "unexpected axioms for {n} {axs}"
  logInfo m!"{n} Kernel.check=true Kernel.isDefEq({spec})=true axioms={axs}"

private meta def checkAxioms (n : Name) : MetaM Unit := do
  for ax in ← Lean.collectAxioms n do
    unless permitted.contains ax do throwError "forbidden dependency {ax} in {n}"

/-- Audit all new declarations in the environment, even those outside the
dependency closure of the five results. With private imports enabled, the
kernel also sees the bodies of the private theorems. -/
public meta def checkProject : MetaM Unit := do
  let env ← getEnv
  if (env.getModuleIdx? `Challenge).isSome then throwError "Challenge was imported"
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames do
    unless (`EffectiveGranville).isPrefixOf mod || mod == `Solution do continue
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for c in env.header.moduleData[idx.toNat]!.constants do
      checkAxioms c.name
      decls := decls + 1
      if let .thmInfo t := c then
        checkProof env t
        proofs := proofs + 1
  logInfo m!"Lean.collectAxioms checked {decls} project declarations. Kernel checked {proofs} theorems."

/-- Run in the full environment so that imported private bodies are visible.
Inspect types, bodies, recursor rules and inductive constructors independently
of the transitive axiom collector. -/
public meta def sweep (roots : Array Name) : MetaM Unit := do
  checkProject
  let env ← getEnv
  unless roots.size == 5 && roots.toList.eraseDups.length == roots.size do
    throwError "expected five distinct public endpoints"
  let mut pending := roots
  let mut seen : NameHashSet := {}
  let mut found : NameSet := {}
  let mut modules : NameSet := {}
  let mut count : Nat := 0
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.checked.get.find? n | throwError "missing dependency {n}"
    if let some i := env.getModuleIdxFor? n then
      modules := modules.insert env.header.moduleNames[i.toNat]!
    checkAxioms n
    if let .axiomInfo _ := c then
      unless permitted.contains n do throwError "unexpected primitive {n}"
      found := found.insert n
    if let .thmInfo _ := c then count := count + 1
    pending := pending ++ c.type.getUsedConstants
    if let some value := c.value? (allowOpaque := true) then
      pending := pending ++ value.getUsedConstants
    if let .inductInfo i := c then pending := pending ++ i.ctors.toArray
    if let .recInfo r := c then
      pending := pending ++ r.all.toArray
      for rule in r.rules do pending := pending ++ rule.rhs.getUsedConstants
  let axs := found.toArray.qsort Name.lt
  unless axs == permitted do throwError "unexpected primitive set {axs}"
  let oai := modules.toArray.filter fun n => (`OAI).isPrefixOf n
  logInfo m!"Lean.collectAxioms and body traversal {roots.size} roots, {seen.size} declarations, {count} theorems, {modules.toArray.size} modules, {oai.size} OAI modules, axioms={axs}"

end EffectiveGranville.Audit
