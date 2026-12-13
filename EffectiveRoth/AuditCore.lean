module

public import Lean

/-! Kernel rechecking and transitive dependency audit. The sweep runs in
the full environment so that all imported private proofs are visible. -/

open Lean
namespace EffectiveRoth.Audit

private meta def permitted := #[`propext, `Classical.choice, `Quot.sound]

public meta def checkEndpoint (n spec : Name) : MetaM Unit := do
  let env ← getEnv
  let some (.thmInfo t) := env.checked.get.find? n | throwError "missing theorem {n}"
  let .ok ty := Lean.Kernel.check env {} t.value | throwError "kernel rejected {n}"
  unless Lean.Kernel.isDefEqGuarded env {} ty t.type do throwError "wrong proof type for {n}"
  unless Lean.Kernel.isDefEqGuarded env {} t.type (mkConst spec) do
    throwError "statement mismatch {n} versus {spec}"
  let axs ← Lean.collectAxioms n
  unless axs == permitted do throwError "unexpected axioms for {n} {axs}"
  logInfo m!"{n} Kernel.check=true Kernel.isDefEq({spec})=true axioms={axs}"

/-- Check each reachable constant with Lean's collector and separately
inspect its type and body, including recursor rules and inductive constructors. -/
public meta def sweep (roots : Array Name) : MetaM Unit := do
  let env ← getEnv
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
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless permitted.contains ax do throwError "forbidden dependency {ax} in {n}"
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

end EffectiveRoth.Audit
