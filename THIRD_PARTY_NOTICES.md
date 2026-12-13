# Sources and adaptations

The 499 Lean modules under `OAI/` come from [OpenAI Math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI), revision `0a7d702ba75db81ba09de7600adeefcd637588c1`. Their Apache-2.0 license text is reproduced in [LICENSE](LICENSE). Original source annotations have been retained.

487 modules are byte-identical to the pinned sources. The remaining 12 carry prominent notices describing their adaptation to Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Paths below are relative to `OAI/NumberTheory`.

| Module | Change |
|---|---|
| ABC/Count/Main | Import the finite-dimensional kernel lemma explicitly. |
| Transcendence/Arith/Place/Approx | Use the multiplicative map law for fractional ideals. |
| Transcendence/Arith/Place/Defs | Use the available finite generation instance. |
| Transcendence/Arith/Place/Value | Apply the log of an exponential directly. |
| Transcendence/Arith/Scl/Rules | Remove two redundant tactic calls. |
| Transcendence/Schanuel/CAT/Basic | Use the renamed unit interval subtraction bound. |
| Transcendence/Schanuel/TensorHeight/FiniteGeneration | Extract a generating set with the submonoid equivalence. |
| Transcendence/Schanuel/TensorHeight/Weights | Use the same equivalence in both directions. |
| Transcendence/Shared/Batcher | Derive the XOR cancellation identities by associativity. |
| Transcendence/Shared/Rank | Use the renamed row independence theorem. |
| Transcendence/Shared/SpectralBooks/Kernel | Update the finite support lemma name. |
| Transcendence/Tensor/Diagonal/HostCargo | Use the current lexicographic order import and import finite maxima. |

## Scope of reuse

The five theorems in [Solution.lean](Solution.lean) build on the OAI integer probe obstruction, derivative elimination, auxiliary polynomial estimates and Witt-ring constructions. The two Granville inequalities, Ridout and reduced Roth use the whole-value scalar Bézout reduction. Unreduced Roth uses the integral trace proof in [EffectiveRoth](EffectiveRoth/Main.lean). The [metadata](formalization.yaml) gives the mathematical references and distinguishes imported theorems from comparison statements.

The original attribution in `OAI/NumberTheory/ABC/Decoder/PacketOption.lean` credits Johannes Hölzl, Johan Commelin, Mario Carneiro and Elias Judin. The header of `OAI/NumberTheory/EffectiveVojta/Obstruction/PaddedPath.lean` credits Johan Commelin and Robert Y. Lewis. These and all other upstream notices remain in the source files.
