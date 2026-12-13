module

import all Solution
import all EffectiveRoth.Statement
import all EffectiveGranville.Charts
import all EffectiveGranville.Statement
public meta import EffectiveGranville.AuditCore

/-! Check the five public proofs and the declarations visible in module
mode. In the full environment, run `sweep endpoints` for the private proofs
and the independent traversal of the entire dependency closure. -/

namespace EffectiveGranville.Audit

public meta def endpoints := #[``EffectiveGranville.effective_granville,
  ``EffectiveGranville.effective_granville_additive, ``EffectiveGranville.effective_ridout,
  ``EffectiveGranville.effective_roth, ``EffectiveGranville.effective_roth_unreduced]

public meta def checkEndpoints : Lean.MetaM Unit := do
  checkEndpoint ``effective_granville ``Descent.granville_cutoff
  checkEndpoint ``effective_granville_additive ``Descent.granville_additive
  checkEndpoint ``effective_ridout ``RidoutStatement
  checkEndpoint ``effective_roth ``RothStatement
  checkEndpoint ``effective_roth_unreduced ``EffectiveRoth.UnreducedStatement

run_meta do
  checkEndpoints
  checkProject

end EffectiveGranville.Audit
