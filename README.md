# Effective Granville, Ridout, and Roth inequalities via whole-value scalar Bézout clearing

**Sigurd Høystad**

[Challenge.lean](Challenge.lean) states five theorems in the namespace `EffectiveGranville`.
[Solution.lean](Solution.lean) proves two radical inequalities and applies the stronger internal estimate to Ridout and Roth for reduced fractions. A separate integral trace argument gives Roth for unreduced fractions. The explicit cutoffs bound where an exceptional denominator can occur, a question a count of exceptions alone leaves open.

## Statements

For the first four results take real $0<ε≤1$ and put $m=⌈1/ε⌉$. Write $R(d,m)$ for `granvilleCutoff d m`. All logarithms are natural. For an integer polynomial $f$ let $h=1+\log\sum_i |f_i|$.

**Binary forms.** Let $F$ be a primitive integral binary form of degree $d≥2$, squarefree over the rationals. It may be reducible. Put $f=F(X,1)$. Equivalently, $f$ has unit content, is separable over the rationals and has degree $d$ or $d-1$. Indeed $F(X,Y)=\sum_i f_i X^i Y^{d-i}$ has the same coefficients and exactly $d-\deg f$ factors of $Y$. At coprime integers $a,q$ of either sign, including either coordinate zero, require $F(a,q)≠0$. Let $H=\log\max(|a|,|q|)$ and $N=\log\operatorname{rad}|F(a,q)|$, counting each prime once, with radical one at a unit.

| Theorem | Result |
|---|---|
| `effective_granville` | If $H>hR(d,m)$, then $dH-N<(2+ε)H$. |
| `effective_granville_additive` | At every height, $(d-2-ε)H<N+dhR(d,m)$. |

**Reduced fractions.** Now take primitive irreducible $f$ in $\mathbb Z[X]$ of degree $d≥2$, a real root $α$ and coprime integers $a,q$ with $q>0$.

* `effective_ridout` also requires $a≠0$. For any finite set $S$ of primes, if $\log q>(h+\sum_{ℓ∈S}\log ℓ)R(d+2,m)$, then

$$
q^{-2-ε}<|α-a/q|\prod_{ℓ∈S}(|a|_ℓ |q|_ℓ).
$$

  Here $|x|_ℓ=ℓ^{-v_ℓ(x)}$ on nonzero rationals. For the empty set the sum vanishes and the product is one. The cutoff still uses $d+2$.

* `effective_roth` uses the original degree. If $\log q>hR(d,m)$, then $q^{-2-ε}<|α-a/q|$.

**Unreduced fractions.** In `effective_roth_unreduced` let $n$ be any natural number, including zero, and let $f$ be an integer polynomial of degree $d≥2$ whose image in $\mathbb Q[X]$ is irreducible. The polynomial may have nonunit content. Measure $h$ on the given coefficients. For any real root $α$ of $f$, integer $x$ and positive integer $y$, the bound is

$$
\log y>d\bigl(h R(d,n+1)+3h\bigr)
\quad\Longrightarrow\quad
y^{-2-1/(n+1)}<|α-x/y|.
$$

Here $x$ and $y$ may share factors. The threshold applies to the original denominator $y$.

**Multiplier.** Use $E=10^4 m$, $s=2^{10^{10}dE}$, $L=2^{2^{s^2}}$ and $S_0=L^{200}$. Then

$$
k=2^{\lceil 2\exp(\exp(\exp S_0))\rceil},\quad
Q=k^2,\quad n_0=Q^2\lceil\exp k\rceil,\quad R(d,m)=\exp(\exp n_0).
$$

Here $n_0$ denotes `Bounds.n d m`, distinct from the index $n$ of the unreduced theorem. The real expression is explicit and noncomputable in Lean. No practical evaluator is supplied. Ridout concerns the two coordinate factors at finite places. General projective finite targets are outside its scope.

## Mathematical context and scope

This formalization is the first public presentation of these explicit uniform effective results and the whole-value scalar Bézout clearing reduction. The [bibliography and automation disclosure](formalization.yaml) record the classical background of Liouville, Roth, Ridout and Granville, as well as the imported proof tools. We have not conducted a comprehensive priority search.

* [W, Theorem B](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L174-L197) concerns moving squarefree forms of degree at least three over number fields. Over the rationals, primitive data give exactly the prime count $N$ above. The coefficient height there uses the maximum norm. [W makes no claim of effective error constants for Theorem B](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L368-L372). Here the field is fixed to the rationals and the additive error is a specified multiple of $1+\log\sum_i |f_i|$, uniform as the coefficients vary. In the cubic example $XY(X-Y)$ the radical counts the primes of $aq(a-q)$.
* [V, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L252-L288) computes an exceptional set and a constant for fixed geometric data. On a fixed marked projective line one can bound heights on the finite exceptional set. The dependence on the varying form is the quantitative issue here.
* Alpöge’s [comparison statements](https://alpo.ge/statements_only.tar.gz) use inclusive lower thresholds and smaller numerical cutoffs. For Ridout they take reciprocal-integer errors and rational irreducibility. Their Roth statement also permits unreduced fractions. The bounds proved here have the strict thresholds displayed above. No proof is imported from that archive.

## How the proofs fit together

1. [Main](EffectiveGranville/Main.lean) proves the cutoff inequality with excess $1/(2m)$ for every positive integer $m$. [Charts](EffectiveGranville/Charts.lean) handles degree two by nonnegativity of $N$ at positive height. In higher degrees, reflection and simultaneous sign reversal allow $q>0$ and $|a|≤q$. [Reduction](EffectiveGranville/Reduction.lean) combines a bound on the real loss $dH-\log|F|$ from [root separation](EffectiveGranville/Arch.lean) with the finite loss $\log|F|-N$.
2. [Factorization](EffectiveGranville/Factorization.lean) groups primes of the entire nonzero value. A valuation $2≤t<E^2$ contributes a prime to $D_t$. For $t≥E^2$ it contributes its $⌊t/E⌋$-th power to $D_E$. Exponent one contributes no excess. With $A=s^6$, $P_e=D_e^{A(e-1)-⌈3eA/E⌉}$ and $M=\prod_e P_e$, the lower bound is $\log M≥A(1-10/E)(\log|F|-N)$. Empty groups contribute one. Coprimality gives bounded integers with $zM+\sum_e w_e\prod_{i≠e}P_i=1$.
3. [Start](EffectiveGranville/Start.lean) uses separate digits for the scalar and the scaled mass. The scalar multiplies that Bézout sum including $zM$ by $(ax+qy)^{s^{12}}$ with $ax+qy=1$ at the target. Helpers recompute the identities, including $F=D_e^eY_e$. Their scalar may vanish. No division by it occurs.
4. At [simultaneous split primes](EffectiveGranville/Split.lean), [Raw](EffectiveGranville/Raw.lean) imposes vanishing in all required directions on one Witt polynomial. [Clear](EffectiveGranville/Clear.lean) scales both derivative inputs using the product of all lines except one. [Cover](EffectiveGranville/Cover.lean) uses distinct pairs of lines to consume powers of the linear combination until a complement has sufficient multiplicity. [Patch](EffectiveGranville/Patch.lean) combines the quotients by the scalar identity through weight $p^{s-1}/2$. [Nonvanishing](EffectiveGranville/Nonvanishing.lean) uses a surviving derivative or a short row paired with the elimination vector.
5. [Assembly](EffectiveGranville/Assembly.lean) fixes the labels and builds probes for unbounded $T$, combining amplification, integral traces, a real isolator and helper simulations. For each fixed pair, [Decoder](EffectiveGranville/Decoder.lean) supplies a common certificate at unbounded primes. [Bridge](EffectiveRoth/Bridge.lean) applies the proved [network obstruction](OAI/NumberTheory/EffectiveVojta/Obstruction/ObstructionOfNetworks.lean) with [network existence](OAI/NumberTheory/EffectiveVojta/Obstruction/NetworkExistence.lean). The [Lean variant](OAI/NumberTheory/EffectiveVojta/Obstruction/CertifiedProbes.lean) uses polynomial dimension bounds in $T$, a helper probe exponent of $-160X$ inside the exponential scale and no congruence modulo four on the certificate primes. The rescaling accommodates this interface. Neither the precise paper hypothesis of V, Theorem 3.1, nor an abc inequality is assumed.
6. Since $1/m≤ε$, the stronger result gives the first endpoint. The positive additive term handles $H≤hR$, including zero. [Ridout](EffectiveGranville/Ridout.lean) applies the strong result to the homogenization of $f$ for reduced Roth and to its product with $XY$ for Ridout. [Adjoining the axes](EffectiveGranville/RidoutForms.lean) preserves content, squarefreeness and coefficient norm. The [finite product](EffectiveGranville/RidoutFinite.lean) removes the full $S$-part of $|aq|$. A hypothetical failure forces real proximity, and the [cutoff margin](EffectiveGranville/RidoutEstimates.lean) absorbs the evaluation and height errors.
7. [Unreduced Roth](EffectiveRoth/Main.lean) uses [fraction reduction](EffectiveRoth/Reduction.lean) to write $x/y=a/q$ with $0<q≤y$. If $\log q>hR(d,n+1)$, the reciprocal-error estimate for $q$ suffices because the exponent is negative. In degree two this estimate follows from [Liouville’s bound](EffectiveRoth/Liouville.lean). In higher degrees [fixed labels](EffectiveRoth/Labels.lean) and [integral trace descent](EffectiveRoth/Assembly.lean) contradict the same probe obstruction. If $\log q≤hR(d,n+1)$, the estimate from Liouville directly rules out a counterexample at the stated threshold on $y$.

## Authorship and dependencies

Under Sigurd Høystad's direction, Gemini Neon and GPT-6.3 Astra (via ChatGPT and OpenAI Codex) contributed to exploration, proof refinement, Lean 4 formalization, porting and preflight verification. The [third-party notices](THIRD_PARTY_NOTICES.md) list the 12 compatibility edits among the 499 Apache-2.0 OAI modules.

## Verification

Use Lean 4.35.0 with Lake on PATH and the committed dependency manifest. With the pinned Mathlib dependencies prepared, run from the repository root

```sh
python3 verify.py
```

The driver builds all proof libraries with fatal warnings, builds the isolated fixture separately and compares its compiled declarations via [Compare.lean](Compare.lean). Only the five fixture statements use placeholders. The driver loads private proofs through standard input, checks all project theorem bodies and traverses the five endpoints. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Logs go under `.lake/verification`. Independent replay is separate from the Python driver. The manual [preflight workflow](.github/workflows/palomar-preflight.yml) targets the selected commit.
