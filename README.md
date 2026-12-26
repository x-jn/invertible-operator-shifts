# Invertible bilateral operator-weighted shifts with transitive commutant

**Jianuo Xu** · [Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Comparison statements](lean/Challenge.lean) · [Proofs](lean/Solution.lean) · [Coverage](docs/coverage.tsv) · [Verification](docs/verification.md)

Let $T$ act on $\ell^2(\mathbb Z,H)$ by $(Tf)_{n+1}=A_n f_n$.
We construct invertible shifts of infinite multiplicity whose commutant has
a dense orbit at every nonzero vector, even though all the weights are
commuting positive operators with a uniform positive lower bound.
Equivalently, the only closed complex subspaces invariant under **every**
bounded operator commuting with $T$ are zero and the entire space.
There are ordinary invariant subspaces, for instance the vectors supported
on the nonnegative integers.

## What is proved

For **Theorem A**, let $P_n$ be commuting nonzero proper orthogonal
projections produced by the construction. The weights are
$A_n=P_n+2^{-16}(I-P_n)$. The norm of the shift is 1 and the norm of
its two-sided inverse is 65536. Both compactness exclusions and both
failures of convergence in Section 7 concern this same shift.

For **Theorem B**, each $0<\varepsilon\le1$ gives a different example.
The weights lie between $e^{-2\varepsilon}I$ and $I$ and converge to $I$
in operator norm at both ends. The spectrum is the unit circle. Powers of
both $T$ and its adjoint converge strongly to zero. At each $n\ge0$,

$$
\frac{\varepsilon n}{\log(n+2)}\le\log\lVert T^{-n}\rVert
\le\frac{40002n}{\log(n+2)}.
$$

The [Comparator configuration](lean/comparator.json) names eight theorems
in the namespace `IBWSRegistry`. Each has an independent application in
[AcceptRegistry.lean](lean/acceptance/AcceptRegistry.lean).

| Compared theorem | Statement and scope | Proof entry |
| --- | --- | --- |
| `two_point` | Theorem A, explicit inverses, positive bounds and dense orbits. Every compact or finite-rank operator in the commutant or the fiber algebra vanishes. Neither tail converges on any nonzero vector. | [RegistryShifts](lean/IBWS/RegistryShifts.lean) |
| `near_identity` | Theorem B, distance at most $1-e^{-2\varepsilon}$ from the unweighted shift and an exact formula for all inverse power norms. | [RegistryShifts](lean/IBWS/RegistryShifts.lean) |
| `root_criterion` | For any bounded operator on a complex Hilbert space, a nonscalar strong subsequential limit of $\lvert T^n\rvert^{1/n}$ suffices for a nontrivial closed hyperinvariant subspace. | [RegistryCriteria](lean/IBWS/RegistryCriteria.lean) |
| `one_end` | For commuting positive weights in a fixed interval $[aI,bI]$ with $a>0$, a nonscalar strong limit on either tail suffices. | [RegistryCriteria](lean/IBWS/RegistryCriteria.lean) |
| `shift_roots` | Under those bounds and commutation, a positive-end strong limit $X$ gives the strong limit acting by $X$ at every coordinate of the Hilbert sum. | [RegistryCriteria](lean/IBWS/RegistryCriteria.lean) |
| `hamid_pearcy` | Problem 4.4 with the original left shift, two central identities, both limiting spectra and eigenvalue restrictions, and unitary equivalence. | [RegistryCriteria](lean/IBWS/RegistryCriteria.lean) |
| `truncation` | The analytic implication of Section 5.4 for a general profile obeying the two relative power bounds. Zeros of the one-sided analytic function are allowed. | [RegistryCriteria](lean/IBWS/RegistryCriteria.lean) |
| `interpolation` | An explicit third construction on a product of circles. The inverse, bounds, stability, unit circle spectrum and asymptotic constant 1 are unconditional. Only its last transitivity implication has the external premise described below. | [RegistryCurve](lean/IBWS/RegistryCurve.lean) |

### Scope of the external input

[Esterle and Volberg, Theorem 5.8, p. 214](https://www.numdam.org/article/ASENS_2002_4_35_2_185_0.pdf#page=30)
supplies an analytic vector in a nonzero proper closed translation-invariant
subspace of a scalar weighted sequence space. The local proposition
`analyticVectorPrinciple` in the last target states exactly the consequence
used, after transporting by multiplication with the weight. The exponents
are both 2 and the quotient tends to zero. The proof establishes the
hypotheses for the example and carries out the deduction from the principle.
**The literature theorem itself remains unformalized here.** No axiom
introduces it. Theorems A and B, Section 6, Section 7 and the separate
truncation theorem are independent of it.

### How the proof works

The fiber is $L^2$ of a countable product of finite cyclic groups, with
normalized Haar measure. Localized translations of the parameter define
operators commuting with the shift. A vector orthogonal to a nonzero
orbit would give scalar sequences with zero convolution at every lag.
On infinitely many long blocks, a strict comparison of two fibers makes
the same truncated coefficients small by two complementary estimates.
For A, a Mahler measure bound contradicts this smallness. For B, propagation
of two lower bounds on a shrinking annulus does so.

The proof uses unweighted Hilbert sums. The inner product is conjugate
linear in the first argument. The paper normalizes the two sequences after
localization. Lean keeps a finite positive constant in the bounds, which
disappears in the final estimates. Block and radial indices start at zero
in the code and one in the paper. The compactness result concerns
$W_0=I$, $W_{n+1}=A_n W_n$ and all bounded $D$ with
$\sup_n\lVert W_n D W_n^{-1}\rVert<\infty$.

The [companion paper, v3](https://hexagonmath.org/2612.07899v3) proves a
stronger chain conclusion in the Hamid–Pearcy class by testing products
on a single fiber. Section 6 here proves a criterion on arbitrary Hilbert
spaces and identifies a strong limit on the whole sum. That class requires
nonscalar limiting spectra. Theorem B has scalar limits. The two shift
constructions do not use the companion proof. See the
[full source and correspondence record](lean/formalization.yaml).

## Reproduce

Use Lean 4.37.1 with the committed Lake manifest. Mathlib is pinned to
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Run from the repository root.
The cache command is useful on a fresh machine.

```sh
cd lean
lake exe cache get
lake build
cd ..
python3 -I tools/verify.py --built
python3 -I tools/check_indices.py
```

Alternatively, `python3 -I tools/verify.py` includes the build.
`bash tools/check-a.sh` selects the Theorem A acceptance file.
The default targets are `IBWS` and `Solution`. The eight deliberate
placeholders in `Challenge.lean` belong exclusively to the independent
Mathlib-only specification. No proof module imports it. The verification
script checks direct applications, prints the expanded specifications,
and requires all reported axiom sets to be subsets of
`propext`, `Classical.choice`, `Quot.sound`. The finite index checks
are regression tests.

On a supported Linux host with the Lake sandbox available, run these
commands in the `lean` directory using clean checkouts.

```sh
lake comparator --config comparator.json
lake check --paranoid
```

The manual [full preflight workflow](.github/workflows/palomar-preflight.yml)
uses Palomar's reusable workflow pinned to a specific revision. A workflow
definition alone does not imply acceptance by a registry.

## Authorship and license

Jianuo Xu directed this project and is the responsible author and maintainer.
OpenAI models, including Codex, contributed extensively to the mathematical
arguments, manuscript, Lean proofs, testing and preparation of the comparison
files. The text is primarily AI-generated. No human verification or priority
claim is made. Kernel checks apply to the formal propositions.

Original text and code are copyright 2026 Jianuo Xu under
[CC BY 4.0](LICENSE). Lean, Mathlib and their dependencies retain their
respective licenses. The bibliography and metadata identify third-party
sources and the corresponding results.
