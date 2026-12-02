# Infinite Capitulation Kernels in Quadratic Extensions of Dedekind Domains (MathOverflow 241808)

Complete, self-contained Lean 4 affirmative resolution of
[MathOverflow question 241808](https://mathoverflow.net/questions/241808) (*"Capitulation of ideal
classes in general Dedekind Domains"*, posed by Benjamin L. Weiss on June 9, 2016), together with a
standalone AMS LaTeX paper.

## Main Results

Let $D$ be a Dedekind domain with (perfect) fraction field $K$, let $L / K$ be a finite field
extension, and let $E$ be the integral closure of $D$ in $L$. Weiss asked whether the capitulation
kernel $\ker(\mathrm{Cl}(D) \to \mathrm{Cl}(E))$—formalized directly via Mathlib's
`MonoidHom.ker (ClassGroup.extendedHom D (integralClosure D L))` with zero custom public
definitions—can be infinite. By localizing the affine coordinate ring
$D_0 = \mathbb{R}[X, Y] / (Y^2 - X^3 - X)$ of the real elliptic curve $W : Y^2 = X^3 + X$ at a
sequence of irreducible real quadratics $X^2 + t_k^2 X + 1$ ($t_k \in (0, 1)$) whose complex roots
give strictly $\mathbb{Z}$-linearly independent points $Q_k = (a_k, i t_k a_k) \in W(\mathbb{C})$
satisfying the twisted conjugation relation $\overline{Q_k} = Q_k + (0, 0)$, we answer this
question in the affirmative and determine the capitulation kernel up to exact group isomorphism:

1. **`Mathoverflow241808.mathoverflow_241808`**: The capitulation kernel
   `MonoidHom.ker (ClassGroup.extendedHom D (integralClosure D L))` need not be finite.
2. **`Mathoverflow241808.infinite_capitulationKernel_equiv`**: There exist a characteristic-zero
   Dedekind domain $D$ (not a field, so with perfect fraction field $K$) and a quadratic field
   extension $L / K$ (`Module.finrank K L = 2`) whose integral closure $E$ of $D$ in $L$ is an
   everywhere unramified torsion-free Dedekind domain with
   $\ker(\mathrm{Cl}(D) \to \mathrm{Cl}(E)) \cong \bigoplus_{n \in \mathbb{N}} \mathbb{Z} / 2\mathbb{Z}$
   (`Multiplicative (ℕ →₀ ZMod 2)`).
3. **`Mathoverflow241808.finite_rank_capitulationKernel`**: For every $N \in \mathbb{N}$,
   truncating the localization to the first $N$ quadratics yields a finitely generated
   $\mathbb{R}$-algebra Dedekind domain $D$ (not a field) and a quadratic extension $L / K$ whose
   integral closure $E$ is a Dedekind domain with
   $\ker(\mathrm{Cl}(D) \to \mathrm{Cl}(E)) \cong (\mathbb{Z} / 2\mathbb{Z})^N$
   (`Multiplicative (Fin N → ZMod 2)`) of exact order $2^N$.
4. **`Mathoverflow241808.capitulationKernel_equiv_cohomology`**: Unramified quadratic Galois
   descent (after Samuel 1964 and Fossum 1973) identifying `MonoidHom.ker (ClassGroup.extendedHom D E)`
   with $H^1(\sigma, E^\times) = Z^1(\sigma, E^\times) / B^1(\sigma, E^\times)$ whenever $E = D[j]$
   ($j^2 = -1$, $2 \in D^\times$) is a torsion-free extension of Dedekind domains with involution
   $\sigma$ fixing $D$ and negating $j$.

All theorems use strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`,
zero custom axioms, zero `decide` tactic or `native_decide`, zero `maxHeartbeats` overrides) and 11
fine-grained Mathlib imports.

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (70 lines).
- `Solution.lean` — re-exports `Mathoverflow241808` for mechanical verification by `lake comparator`.
- `Mathoverflow241808.lean` — complete self-contained Lean 4 formalization (5,526 lines).
- `paper/mathoverflow_241808.tex`, `paper/mathoverflow_241808.pdf` — standalone 9-page AMS LaTeX paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification (4 exported theorems).
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
