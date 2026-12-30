module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

namespace OddRamseyCliques

/-- **Theorem 2.1 + Equation (2) (`arXiv:2612.11800`)**: For every `p ≥ 4` and `m ≥ 2`, there
exists a `K_p`-odd edge coloring of `K_{2^(m^p)}` using at most `2 ^ ((2 * p + 3) * m ^ (p - 1))`
colors. -/
theorem odd_ramsey_clique_constructive_level (p m : ℕ) (hp : 4 ≤ p) (hm : 2 ≤ m) :
    ∃ (k : ℕ) (c : Sym2 (Fin (2 ^ (m ^ p))) → Fin k),
      k ≤ 2 ^ ((2 * p + 3) * m ^ (p - 1)) ∧
      ∀ S : Finset (Fin (2 ^ (m ^ p))), S.card = p →
        ∃ col : Fin k,
          Odd (Set.ncard {e : Sym2 (Fin (2 ^ (m ^ p))) |
            ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col}) := by
  sorry

/-- **Theorem 1.2 (Explicit finite-`n` bound, `arXiv:2612.11800`)**: For every `p ≥ 4` and `n ≥ 2`,
there exists a `K_p`-odd edge coloring of `K_n` with `k` colors satisfying
`(k : ℝ) ≤ exp ((2p + 3) · 2^(p-1) · (log 2)^(1/p) · (log n)^((p-1)/p))`. -/
theorem odd_ramsey_clique_explicit_bound (p n : ℕ) (hp : 4 ≤ p) (hn : 2 ≤ n) :
    ∃ (k : ℕ) (c : Sym2 (Fin n) → Fin k),
      (k : ℝ) ≤ Real.exp ((2 * (p : ℝ) + 3) * (2 : ℝ) ^ (p - 1) *
        (Real.log 2) ^ ((1 : ℝ) / (p : ℝ)) *
        (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ))) ∧
      ∀ S : Finset (Fin n), S.card = p →
        ∃ col : Fin k,
          Odd (Set.ncard {e : Sym2 (Fin n) |
            ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col}) := by
  sorry

/-- **Theorem 1.2 (`exp(O_p((log n)^((p-1)/p)))`, `arXiv:2612.11800`)**: For every fixed `p ≥ 4`,
there exists `C > 0` such that for all `n ≥ 2`, `K_n` admits a `K_p`-odd edge coloring with at
most `exp (C · (log n)^((p-1)/p))` colors. -/
theorem odd_ramsey_clique_subpolynomial_bound (p : ℕ) (hp : 4 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (k : ℕ) (c : Sym2 (Fin n) → Fin k),
        (k : ℝ) ≤ Real.exp (C * (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ))) ∧
        ∀ S : Finset (Fin n), S.card = p →
          ∃ col : Fin k,
            Odd (Set.ncard {e : Sym2 (Fin n) |
              ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col}) := by
  sorry

/-- **Theorem 1.2 (`f(n, p) = n^{o(1)}`, `arXiv:2612.11800`)**: For every fixed `p ≥ 4` and every
`ε > 0`, for all sufficiently large `n`, `K_n` admits a `K_p`-odd edge coloring using at most
`n ^ ε` colors. -/
theorem odd_ramsey_clique_little_o (p : ℕ) (hp : 4 ≤ p) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (k : ℕ) (c : Sym2 (Fin n) → Fin k),
        (k : ℝ) ≤ (n : ℝ) ^ ε ∧
        ∀ S : Finset (Fin n), S.card = p →
          ∃ col : Fin k,
            Odd (Set.ncard {e : Sym2 (Fin n) |
              ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col}) := by
  sorry

/-- **Section 1 remark (`arXiv:2612.11800`)**: When `Odd (p.choose 2)` (i.e. `p ≡ 2, 3 (mod 4)`),
a single color suffices for a `K_p`-odd edge coloring of `K_n`. -/
theorem odd_ramsey_clique_one_color_of_odd_edges (p n : ℕ) (hodd : Odd (p.choose 2)) :
    ∃ c : Sym2 (Fin n) → Fin 1,
      ∀ S : Finset (Fin n), S.card = p →
        ∃ col : Fin 1,
          Odd (Set.ncard {e : Sym2 (Fin n) |
            ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col}) := by
  sorry

/-- **Section 1 remark (`arXiv:2612.11800`)**: When `Even (p.choose 2)` (i.e. `p ≡ 0, 1 (mod 4)`),
no `K_p`-odd edge coloring of `K_n` can contain a monochromatic copy of `K_p`. -/
theorem no_monochromatic_clique_of_odd_coloring {n k : ℕ} (p : ℕ) (heven : Even (p.choose 2))
    (c : Sym2 (Fin n) → Fin k)
    (hc : ∀ S : Finset (Fin n), S.card = p →
      ∃ col : Fin k,
        Odd (Set.ncard {e : Sym2 (Fin n) |
          ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col})) :
    ∀ S : Finset (Fin n), S.card = p →
      ¬ ∃ col : Fin k, ∀ e : Sym2 (Fin n), ¬ e.IsDiag → (∀ v ∈ e, v ∈ S) → c e = col := by
  sorry

end OddRamseyCliques
