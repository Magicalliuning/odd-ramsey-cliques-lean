module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OddRamseyCliques

public section

namespace OddRamseyCliques

theorem odd_ramsey_clique_constructive_level (p m : ℕ) (hp : 4 ≤ p) (hm : 2 ≤ m) :
    ∃ (k : ℕ) (c : Sym2 (Fin (2 ^ (m ^ p))) → Fin k),
      k ≤ 2 ^ ((2 * p + 3) * m ^ (p - 1)) ∧
      ∀ S : Finset (Fin (2 ^ (m ^ p))), S.card = p →
        ∃ col : Fin k,
          Odd (Set.ncard {e : Sym2 (Fin (2 ^ (m ^ p))) |
            ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col}) :=
  odd_ramsey_clique_constructive_level_proof p m hp hm

theorem odd_ramsey_clique_explicit_bound (p n : ℕ) (hp : 4 ≤ p) (hn : 2 ≤ n) :
    ∃ (k : ℕ) (c : Sym2 (Fin n) → Fin k),
      (k : ℝ) ≤ Real.exp ((2 * (p : ℝ) + 3) * (2 : ℝ) ^ (p - 1) *
        (Real.log 2) ^ ((1 : ℝ) / (p : ℝ)) *
        (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ))) ∧
      ∀ S : Finset (Fin n), S.card = p →
        ∃ col : Fin k,
          Odd (Set.ncard {e : Sym2 (Fin n) |
            ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col}) :=
  odd_ramsey_clique_explicit_bound_proof p n hp hn

theorem odd_ramsey_clique_subpolynomial_bound (p : ℕ) (hp : 4 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (k : ℕ) (c : Sym2 (Fin n) → Fin k),
        (k : ℝ) ≤ Real.exp (C * (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ))) ∧
        ∀ S : Finset (Fin n), S.card = p →
          ∃ col : Fin k,
            Odd (Set.ncard {e : Sym2 (Fin n) |
              ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col}) :=
  odd_ramsey_clique_subpolynomial_bound_proof p hp

theorem odd_ramsey_clique_little_o (p : ℕ) (hp : 4 ≤ p) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (k : ℕ) (c : Sym2 (Fin n) → Fin k),
        (k : ℝ) ≤ (n : ℝ) ^ ε ∧
        ∀ S : Finset (Fin n), S.card = p →
          ∃ col : Fin k,
            Odd (Set.ncard {e : Sym2 (Fin n) |
              ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col}) :=
  odd_ramsey_clique_little_o_proof p hp ε hε

theorem odd_ramsey_clique_one_color_of_odd_edges (p n : ℕ) (hodd : Odd (p.choose 2)) :
    ∃ c : Sym2 (Fin n) → Fin 1,
      ∀ S : Finset (Fin n), S.card = p →
        ∃ col : Fin 1,
          Odd (Set.ncard {e : Sym2 (Fin n) |
            ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col}) :=
  odd_ramsey_clique_one_color_of_odd_edges_proof p n hodd

theorem no_monochromatic_clique_of_odd_coloring {n k : ℕ} (p : ℕ) (heven : Even (p.choose 2))
    (c : Sym2 (Fin n) → Fin k)
    (hc : ∀ S : Finset (Fin n), S.card = p →
      ∃ col : Fin k,
        Odd (Set.ncard {e : Sym2 (Fin n) |
          ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col})) :
    ∀ S : Finset (Fin n), S.card = p →
      ¬ ∃ col : Fin k, ∀ e : Sym2 (Fin n), ¬ e.IsDiag → (∀ v ∈ e, v ∈ S) → c e = col :=
  no_monochromatic_clique_of_odd_coloring_proof p heven c hc

end OddRamseyCliques
