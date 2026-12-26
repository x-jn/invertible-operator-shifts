# Invertible bilateral operator-weighted shifts with transitive commutant

**Jianuo Xu** · [Hexagon 2612.08090](https://hexagonmath.org/2612.08090) · [Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Comparison statements](lean/Challenge.lean) · [Proofs](lean/Solution.lean) · [Coverage](docs/coverage.tsv) · [Verification](docs/verification.md)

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

In **Section 5**, an interpolated family of scalar profiles gives a third
shift for which the ratio of the logarithmic inverse power norm to
$n/\log(n+2)$ tends to 1. The new argument in Sections 5.5–5.7 proves
transitivity directly on that same shift.

The [Comparator configuration](lean/comparator.json) names nine theorems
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
| `bilateral_uniqueness` | For separated profiles, two bilateral sequences in the specified weighted spaces with zero convolution at all integer lags must have a zero factor. | [RegistryCurve](lean/IBWS/RegistryCurve.lean) |
| `interpolation` | Explicit weights on a product of circles with a two-sided inverse, stability, unit circle spectrum, asymptotic constant 1 and a transitive commutant. | [RegistryCurve](lean/IBWS/RegistryCurve.lean) |

### Two arguments for the interpolated example

The direct proof treats both Laurent tails. A moving truncation propagates
a lower bound to a short arc near any chosen angle. A second truncation
on a larger scale permits division on a circle surrounding a given point.
Applying the resulting coefficient estimates twice forces a zero factor.
See [the scalar theorem](lean/IBWS/DirectWeights.lean) and
[its application to the shift](lean/IBWS/DirectShift.lean).

The [first version](https://hexagonmath.org/2612.08090v1) used
[Esterle and Volberg, Theorem 5.8, p. 214](https://www.numdam.org/article/ASENS_2002_4_35_2_185_0.pdf#page=30)
to get a one-sided analytic vector. Sections 5.3–5.4 retain that argument.
The alternative Lean lemma `IBWS.Interp.curve_separates` takes the precise
analytic-vector consequence `EV58` as a hypothesis. That general literature
result remains unformalized here. All nine comparison targets are independent
of it, including transitivity in `IBWSRegistry.interpolation`.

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
nonscalar limiting spectra. Theorem B has scalar limits. The three shift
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
The default targets are `IBWS` and `Solution`. The nine deliberate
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
