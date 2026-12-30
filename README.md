# A Subpolynomial Bound for the Odd-Ramsey Numbers of Cliques (`arXiv:2612.11800`)

Self-contained Lean 4 (`v4.35.0`, pure Mathlib) formalization of Yixuan Zhang,
[*A subpolynomial bound for the odd-Ramsey numbers of cliques*](https://arxiv.org/abs/2612.11800).

## Formalized Results (`Challenge.lean` / `Solution.lean`)

All 6 theorems are stated over pure Mathlib types (`Sym2`, `Fin`, `Finset`, `Set.ncard`, `Real.exp`, `Real.log`, `Real.rpow`) with zero custom definitions in `Challenge.lean` and strictly standard axioms (`propext`, `Quot.sound`, `Classical.choice`):

1. **`OddRamseyCliques.odd_ramsey_clique_constructive_level`** (Theorem 2.1 + Eq. 2): For every $p \ge 4$ and $m \ge 2$, constructs a $K_p$-odd edge coloring of $K_{2^{m^p}}$ using at most $2^{(2p+3) m^{p-1}}$ colors.
2. **`OddRamseyCliques.odd_ramsey_clique_explicit_bound`** (Theorem 1.2, explicit finite-$n$ bound): For every $p \ge 4$ and $n \ge 2$, constructs a $K_p$-odd edge coloring of $K_n$ with at most $\exp\bigl((2p+3)\, 2^{p-1} (\log 2)^{1/p} (\log n)^{(p-1)/p}\bigr)$ colors.
3. **`OddRamseyCliques.odd_ramsey_clique_subpolynomial_bound`** (Theorem 1.2, Eq. 1): For every fixed $p \ge 4$, $f(n, p) \le \exp\bigl(O_p((\log n)^{(p-1)/p})\bigr)$.
4. **`OddRamseyCliques.odd_ramsey_clique_little_o`** (Theorem 1.2, Eq. 1): For every fixed $p \ge 4$ and every $\varepsilon > 0$, $f(n, p) \le n^\varepsilon$ for all sufficiently large $n$ ($f(n, p) = n^{o(1)}$).
5. **`OddRamseyCliques.odd_ramsey_clique_one_color_of_odd_edges`** (Section 1): Whenever $\binom{p}{2}$ is odd ($p \equiv 2, 3 \pmod 4$), $1$ color suffices.
6. **`OddRamseyCliques.no_monochromatic_clique_of_odd_coloring`** (Section 1): Whenever $\binom{p}{2}$ is even ($p \equiv 0, 1 \pmod 4$), no $K_p$-odd coloring contains a monochromatic $K_p$.

## Module Structure

- `OddRamseyCliques/Construction.lean`: Recursive word sets $A_h$, strict lexicographic order, signed/unsigned recursive edge colorings $\widehat{c}_h$ and $c_h$, Equation (3) coordinate recovery, inductive `CoordPath`, and exact integer proof of the Eq. (2) color bound $t_H \le 2^{(2H+5) m^H}$.
- `OddRamseyCliques/Exclusion.lean`: Partition refinement chain $(P_0, \dots, P_r)$, all three cases of Claim 2.2 (`claim_partition_parity`), and Theorem 2.1 (`prop_exclusion_proof`).
- `OddRamseyCliques/MainBound.lean`: Pullback to `Sym2 (Fin n) → Fin k`, explicit/asymptotic/$n^{o(1)}$ bounds of Theorem 1.2, and Section 1 remarks.
- `Challenge.lean` / `Solution.lean`: Standalone pure-Mathlib challenge statements and verified proofs checked by `lake comparator` (`Lean` + `nanoda_bin` + `con-ron`).
