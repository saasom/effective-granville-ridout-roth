module

import all EffectiveRoth.Main
public meta import EffectiveRoth.AuditCore

/-! Check the proof terms of both public endpoints directly against the
Mathlib-only statements. The full-environment driver in verify.py also
invokes the dependency sweep on these same two declarations. -/

namespace EffectiveRoth.Audit

public meta def endpoints := #[``EffectiveRoth.effective_roth, ``EffectiveRoth.effective_roth_unreduced]

run_meta do
  checkEndpoint ``EffectiveRoth.effective_roth ``EffectiveRoth.ReducedStatement
  checkEndpoint ``EffectiveRoth.effective_roth_unreduced ``EffectiveRoth.UnreducedStatement

end EffectiveRoth.Audit
