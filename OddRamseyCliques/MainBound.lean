module

public import OddRamseyCliques.Construction
public import OddRamseyCliques.Exclusion
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.EquivFin

public section

namespace OddRamseyCliques

open scoped Classical

/-! ### `K_p`-odd edge colorings on `Sym2 (Fin n)` -/

/-- A `k`-coloring `c : Sym2 (Fin n) → Fin k` of the edges of `K_n` is `K_p`-odd if every
`p`-element subset `S ⊆ Fin n` has some color appearing on an odd number of its edges. -/
@[expose] def IsKpOddColoring {n k : ℕ} (p : ℕ) (c : Sym2 (Fin n) → Fin k) : Prop :=
  ∀ S : Finset (Fin n), S.card = p →
    ∃ col : Fin k,
      Odd (Set.ncard {e : Sym2 (Fin n) | ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col})

/-- Pull back the constructive coloring `colEdge` on `Word m (p - 1)` along any injection
`ι : Fin n → Word m (p - 1)` to obtain a `K_p`-odd coloring of `K_n` with
`Fintype.card (Color m (p - 1))` colors. -/
theorem exists_kp_odd_of_le_card {p m n : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (hn : n ≤ 2 ^ (m ^ p)) :
    ∃ (k : ℕ) (c : Sym2 (Fin n) → Fin k),
      k ≤ 2 ^ ((2 * p + 3) * m ^ (p - 1)) ∧ IsKpOddColoring p c := by
  let H := p - 1
  have hH1 : H + 1 = p := by omega
  have hcardW : Fintype.card (Word m H) = 2 ^ (m ^ p) := by
    rw [card_word m H, hH1]
  let eW : Word m H ≃ Fin (2 ^ (m ^ p)) := Fintype.equivFinOfCardEq hcardW
  let ι : Fin n → Word m H := fun i => eW.symm (Fin.castLE hn i)
  have hι : Function.Injective ι := fun i j h =>
    Fin.castLE_injective hn (eW.symm.injective h)
  let k := Fintype.card (Color m H)
  have hk_pos : 0 < k := card_color_pos m (by omega) H
  let eCol : Color m H ≃ Fin k := Fintype.equivFin (Color m H)
  let c0 : Fin k := ⟨0, hk_pos⟩
  let c : Sym2 (Fin n) → Fin k :=
    Sym2.lift ⟨fun u v => if h : u = v then c0 else eCol (colEdge (ι u) (ι v) (fun heq => h (hι heq))),
      by
        intro u v
        by_cases huv : u = v
        · subst huv; simp
        · have hvu : v ≠ u := Ne.symm huv
          simp only [huv, hvu, ↓reduceDIte]
          exact congrArg eCol (colEdge_symm _)⟩
  have hk_bound : k ≤ 2 ^ ((2 * p + 3) * m ^ (p - 1)) := by
    have h2 : 2 * H + 5 = 2 * p + 3 := by omega
    simpa only [k, H, h2] using card_color_le hm H
  refine ⟨k, c, hk_bound, ?_⟩
  intro S hS
  let V : Finset (Word m H) := S.image ι
  have hV : V.card = p := by
    rw [Finset.card_image_of_injective S hι, hS]
  obtain ⟨colW, hoddW⟩ := prop_exclusion_proof (m := m) hp V hV
  refine ⟨eCol colW, ?_⟩
  let E₁ : Finset (Word m H × Word m H) :=
    (V ×ˢ V).filter fun e => ∃ hlt : wordLT m H e.1 e.2, colOrd m H e.1 e.2 hlt = colW
  let E₂ : Finset (Sym2 (Fin n)) :=
    Finset.univ.filter fun e : Sym2 (Fin n) => ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = eCol colW
  have hset_eq : {e : Sym2 (Fin n) | ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = eCol colW} = (E₂ : Set (Sym2 (Fin n))) := by
    ext e; simp [E₂]
  rw [hset_eq, Set.ncard_coe_finset]
  -- Bijection between `E₁` and `E₂`!
  have hcard_eq : E₂.card = E₁.card := by
    symm
    -- Every `x ∈ V` has a unique preimage in `S`
    have hpre : ∀ x ∈ V, ∃ u ∈ S, ι u = x := fun x hx => Finset.mem_image.mp hx
    let invV (x : Word m H) : Fin n :=
      if h : x ∈ V then (hpre x h).choose else ⟨0, by
        have : 0 < S.card := by omega
        obtain ⟨u, _⟩ := Finset.card_pos.mp this
        exact Nat.lt_of_le_of_lt (Nat.zero_le u.val) u.isLt⟩
    have hinvV_mem : ∀ x ∈ V, invV x ∈ S := fun x hx => by
      simp only [invV, hx, ↓reduceDIte]; exact (hpre x hx).choose_spec.1
    have hinvV_eq : ∀ x ∈ V, ι (invV x) = x := fun x hx => by
      simp only [invV, hx, ↓reduceDIte]; exact (hpre x hx).choose_spec.2
    have hinvV_of_mem : ∀ u ∈ S, invV (ι u) = u := fun u hu =>
      hι (hinvV_eq (ι u) (Finset.mem_image_of_mem ι hu))
    refine Finset.card_bij (fun p _ => s(invV p.1, invV p.2)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp1
      simp only [E₁, Finset.mem_filter, Finset.mem_product] at hp1
      rcases hp1 with ⟨⟨hxV, hyV⟩, hlt, hcol_eq⟩
      simp only [E₂, Finset.mem_filter, Finset.mem_univ, true_and]
      have huS := hinvV_mem x hxV
      have hvS := hinvV_mem y hyV
      have hne_xy : x ≠ y := fun h => wordLT_irrefl m H x (h ▸ hlt)
      have hne_uv : invV x ≠ invV y := fun h => by
        apply hne_xy
        rw [← hinvV_eq x hxV, ← hinvV_eq y hyV, h]
      refine ⟨?_, ?_, ?_⟩
      · rw [Sym2.mk_isDiag_iff]; exact hne_uv
      · intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact huS
        · exact hvS
      · change (if h : invV x = invV y then c0 else eCol (colEdge (ι (invV x)) (ι (invV y)) _)) = eCol colW
        simp only [hne_uv, ↓reduceDIte]
        apply congrArg eCol
        have hlt' : wordLT m H (ι (invV x)) (ι (invV y)) := by
          rw [hinvV_eq x hxV, hinvV_eq y hyV]; exact hlt
        rw [colEdge_of_lt hlt']
        have hceq : colOrd m H (ι (invV x)) (ι (invV y)) hlt' = colOrd m H x y hlt := by
          congr 1
          · exact hinvV_eq x hxV
          · exact hinvV_eq y hyV
        exact hceq.trans hcol_eq
    · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
      simp only [E₁, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      rcases hp₁ with ⟨⟨hx₁V, hy₁V⟩, hlt₁, _⟩
      rcases hp₂ with ⟨⟨hx₂V, hy₂V⟩, hlt₂, _⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hx : x₁ = x₂ := by rw [← hinvV_eq x₁ hx₁V, ← hinvV_eq x₂ hx₂V, h1]
        have hy : y₁ = y₂ := by rw [← hinvV_eq y₁ hy₁V, ← hinvV_eq y₂ hy₂V, h2]
        exact Prod.ext hx hy
      · exfalso
        have hx : x₁ = y₂ := by rw [← hinvV_eq x₁ hx₁V, ← hinvV_eq y₂ hy₂V, h1]
        have hy : y₁ = x₂ := by rw [← hinvV_eq y₁ hy₁V, ← hinvV_eq x₂ hx₂V, h2]
        subst hx; subst hy
        exact wordLT_asymm m H hlt₁ hlt₂
    · intro e he
      simp only [E₂, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨hndiag, hsubS, hce⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hndiag
        have huS : u ∈ S := hsubS u (Sym2.mem_mk_left u v)
        have hvS : v ∈ S := hsubS v (Sym2.mem_mk_right u v)
        have hce' : colEdge (ι u) (ι v) (fun h => huv (hι h)) = colW := by
          have h1 : eCol (colEdge (ι u) (ι v) (fun h => huv (hι h))) = eCol colW := by
            simpa only [c, Sym2.lift_mk, huv, ↓reduceDIte] using hce
          exact eCol.injective h1
        rcases wordLT_trichotomy m H (ι u) (ι v) with hlt | heq | hgt
        · refine ⟨(ι u, ι v), ?_, ?_⟩
          · simp only [E₁, Finset.mem_filter, Finset.mem_product]
            refine ⟨⟨Finset.mem_image_of_mem ι huS, Finset.mem_image_of_mem ι hvS⟩, hlt, ?_⟩
            rwa [← colEdge_of_lt hlt]
          · rw [hinvV_of_mem u huS, hinvV_of_mem v hvS]
        · exact absurd (hι heq) huv
        · refine ⟨(ι v, ι u), ?_, ?_⟩
          · simp only [E₁, Finset.mem_filter, Finset.mem_product]
            refine ⟨⟨Finset.mem_image_of_mem ι hvS, Finset.mem_image_of_mem ι huS⟩, hgt, ?_⟩
            rw [← colEdge_of_lt hgt, colEdge_symm]
            exact hce'
          · rw [hinvV_of_mem v hvS, hinvV_of_mem u huS, Sym2.eq_swap]
  rw [hcard_eq]
  exact hoddW

/-- **Theorem 2.1 + Eq. (2) (`arXiv:2612.11800`)**: On `2 ^ (m ^ p)` vertices, `c_{p-1}` gives a
`K_p`-odd coloring using at most `2 ^ ((2 * p + 3) * m ^ (p - 1))` colors. -/
theorem odd_ramsey_clique_constructive_level_proof (p m : ℕ) (hp : 4 ≤ p) (hm : 2 ≤ m) :
    ∃ (k : ℕ) (c : Sym2 (Fin (2 ^ (m ^ p))) → Fin k),
      k ≤ 2 ^ ((2 * p + 3) * m ^ (p - 1)) ∧ IsKpOddColoring p c :=
  exists_kp_odd_of_le_card (by omega) hm (le_refl _)

/-! ### Theorem 1.2 (`thm:main`): Explicit finite-`n`, `O_p`, and `n^{o(1)}` bounds -/

/-- **Theorem 1.2 (Explicit finite-`n` bound, `arXiv:2612.11800`)**: For every `p ≥ 4` and `n ≥ 2`,
there exists a `K_p`-odd edge coloring of `K_n` with `k` colors satisfying
`(k : ℝ) ≤ exp ((2p + 3) · 2^(p-1) · (log 2)^(1/p) · (log n)^((p-1)/p))`. -/
theorem odd_ramsey_clique_explicit_bound_proof (p n : ℕ) (hp : 4 ≤ p) (hn : 2 ≤ n) :
    ∃ (k : ℕ) (c : Sym2 (Fin n) → Fin k),
      (k : ℝ) ≤ Real.exp ((2 * (p : ℝ) + 3) * (2 : ℝ) ^ (p - 1) *
        (Real.log 2) ^ ((1 : ℝ) / (p : ℝ)) *
        (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ))) ∧
      IsKpOddColoring p c := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) hn_real
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlogn_ge
  let L : ℝ := Real.log (n : ℝ) / Real.log 2
  have hL_ge1 : 1 ≤ L := (one_le_div hlog2_pos).mpr hlogn_ge
  have hL_pos : 0 < L := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let x : ℝ := L ^ ((1 : ℝ) / (p : ℝ))
  have hx_ge1 : 1 ≤ x := Real.one_le_rpow hL_ge1 (by positivity)
  let m : ℕ := max 2 (Nat.ceil x)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hx_le_m : x ≤ (m : ℝ) := by
    calc x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
      _ ≤ (m : ℝ) := by exact_mod_cast le_max_right 2 (Nat.ceil x)
  have hm_le_2x : (m : ℝ) ≤ 2 * x := by
    have hceil_le : (Nat.ceil x : ℝ) ≤ 2 * x := by
      have h1 : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have h2_le : (2 : ℝ) ≤ 2 * x := by linarith
    dsimp only [m]
    rw [Nat.cast_max]
    exact max_le (by push_cast; linarith) hceil_le
  -- Check `n ≤ 2 ^ (m ^ p)`
  have hn_le : n ≤ 2 ^ (m ^ p) := by
    have hL_eq : x ^ (p : ℝ) = L := by
      dsimp only [x]
      rw [← Real.rpow_mul (le_of_lt hL_pos), one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one]
    have hL_le_mp : L ≤ ((m ^ p : ℕ) : ℝ) := by
      rw [← hL_eq, Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) p]
      exact Real.rpow_le_rpow (by linarith) hx_le_m (by positivity)
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (m ^ p)) := by
      rw [Real.log_pow]
      have := (div_le_iff₀ hlog2_pos).mp hL_le_mp
      exact this
    have hreal_le : (n : ℝ) ≤ (2 : ℝ) ^ (m ^ p) :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le
    exact_mod_cast hreal_le
  obtain ⟨k, c, hk_nat, hc_odd⟩ := exists_kp_odd_of_le_card (by omega) hm2 hn_le
  refine ⟨k, c, ?_, hc_odd⟩
  -- Bound `(k : ℝ) ≤ exp (...)`
  have hk_real : (k : ℝ) ≤ (2 : ℝ) ^ ((2 * p + 3) * m ^ (p - 1)) := by exact_mod_cast hk_nat
  have hpow_exp : (2 : ℝ) ^ ((2 * p + 3) * m ^ (p - 1)) =
      Real.exp ((((2 * p + 3) * m ^ (p - 1) : ℕ) : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  rw [hpow_exp] at hk_real
  refine le_trans hk_real (Real.exp_le_exp.mpr ?_)
  push_cast
  have hm_pow : (m : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ (p - 1) * x ^ (p - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hm_le_2x (p - 1)
  have hx_pow : x ^ (p - 1) = L ^ (((p : ℝ) - 1) / (p : ℝ)) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
    congr 1
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
    rw [hp1]; ring
  have hL_split : L ^ (((p : ℝ) - 1) / (p : ℝ)) * Real.log 2 =
      (Real.log 2) ^ ((1 : ℝ) / (p : ℝ)) * (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) := by
    dsimp only [L]
    rw [Real.div_rpow (le_of_lt hlogn_pos) (le_of_lt hlog2_pos)]
    have hlog2_split : Real.log 2 =
        (Real.log 2) ^ ((1 : ℝ) / (p : ℝ)) * (Real.log 2) ^ (((p : ℝ) - 1) / (p : ℝ)) := by
      rw [← Real.rpow_add hlog2_pos]
      have h1 : (1 : ℝ) / (p : ℝ) + ((p : ℝ) - 1) / (p : ℝ) = 1 := by
        field_simp; ring
      rw [h1, Real.rpow_one]
    have hden_ne : (Real.log 2) ^ (((p : ℝ) - 1) / (p : ℝ)) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos hlog2_pos _)
    have hlog2_div : Real.log 2 / (Real.log 2) ^ (((p : ℝ) - 1) / (p : ℝ)) =
        (Real.log 2) ^ ((1 : ℝ) / (p : ℝ)) := by
      rw [div_eq_iff hden_ne]
      exact hlog2_split
    calc
      (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) / (Real.log 2) ^ (((p : ℝ) - 1) / (p : ℝ)) *
          Real.log 2
        = (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) *
            (Real.log 2 / (Real.log 2) ^ (((p : ℝ) - 1) / (p : ℝ))) := by ring
      _ = (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) * (Real.log 2) ^ ((1 : ℝ) / (p : ℝ)) := by
            rw [hlog2_div]
      _ = (Real.log 2) ^ ((1 : ℝ) / (p : ℝ)) * (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) := by ring
  calc (2 * (p : ℝ) + 3) * (m : ℝ) ^ (p - 1) * Real.log 2
      ≤ (2 * (p : ℝ) + 3) * ((2 : ℝ) ^ (p - 1) * x ^ (p - 1)) * Real.log 2 := by
        gcongr
    _ = (2 * (p : ℝ) + 3) * (2 : ℝ) ^ (p - 1) * (L ^ (((p : ℝ) - 1) / (p : ℝ)) * Real.log 2) := by
        rw [hx_pow]; ring
    _ = (2 * (p : ℝ) + 3) * (2 : ℝ) ^ (p - 1) *
          (Real.log 2) ^ ((1 : ℝ) / (p : ℝ)) *
          (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) := by
        rw [hL_split]; ring

/-- **Theorem 1.2 (`exp(O_p((log n)^((p-1)/p)))`, `arXiv:2612.11800`)**: For every fixed `p ≥ 4`,
there exists a constant `C > 0` such that for every `n ≥ 2`, `K_n` admits a `K_p`-odd coloring
with at most `exp (C * (log n)^((p - 1) / p))` colors. -/
theorem odd_ramsey_clique_subpolynomial_bound_proof (p : ℕ) (hp : 4 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (k : ℕ) (c : Sym2 (Fin n) → Fin k),
        (k : ℝ) ≤ Real.exp (C * (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ))) ∧
        IsKpOddColoring p c := by
  let C : ℝ := (2 * (p : ℝ) + 3) * (2 : ℝ) ^ (p - 1) * (Real.log 2) ^ ((1 : ℝ) / (p : ℝ))
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := by
    dsimp only [C]
    have h1 : (0 : ℝ) < 2 * (p : ℝ) + 3 := by positivity
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := by positivity
    have h3 : (0 : ℝ) < (Real.log 2) ^ ((1 : ℝ) / (p : ℝ)) := Real.rpow_pos_of_pos hlog2_pos _
    positivity
  refine ⟨C, hC_pos, fun n hn => odd_ramsey_clique_explicit_bound_proof p n hp hn⟩

/-- **Theorem 1.2 (`n^{o(1)}` corollary, `arXiv:2612.11800`)**: For every fixed `p ≥ 4` and every
`ε > 0`, for all sufficiently large `n`, `K_n` admits a `K_p`-odd coloring with at most `n ^ ε`
colors. -/
theorem odd_ramsey_clique_little_o_proof (p : ℕ) (hp : 4 ≤ p) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (k : ℕ) (c : Sym2 (Fin n) → Fin k),
        (k : ℝ) ≤ (n : ℝ) ^ ε ∧ IsKpOddColoring p c := by
  obtain ⟨C, hC_pos, hbound⟩ := odd_ramsey_clique_subpolynomial_bound_proof p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let M : ℝ := (C / ε) ^ p
  let N₀ : ℕ := max 2 (Nat.ceil (Real.exp M))
  refine ⟨N₀, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  obtain ⟨k, c, hk_le, hc_odd⟩ := hbound n hn2
  refine ⟨k, c, ?_, hc_odd⟩
  have hexp_le : Real.exp M ≤ (n : ℝ) := by
    calc Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
      _ ≤ (N₀ : ℝ) := by exact_mod_cast le_max_right 2 _
      _ ≤ (n : ℝ) := by exact_mod_cast hn
  have hM_le_logn : M ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp M]
    exact Real.log_le_log (Real.exp_pos M) hexp_le
  have hCe_le : C / ε ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / (p : ℝ)) := by
    have h1 : C / ε = M ^ ((1 : ℝ) / (p : ℝ)) := by
      dsimp only [M]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (ne_of_gt hp_pos), Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hM_le_logn (by positivity)
  have hC_mul_le : C * (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) ≤ ε * Real.log (n : ℝ) := by
    have hsplit : (Real.log (n : ℝ)) ^ ((1 : ℝ) / (p : ℝ)) *
        (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) = Real.log (n : ℝ) := by
      rw [← Real.rpow_add hlogn_pos]
      have h1 : (1 : ℝ) / (p : ℝ) + ((p : ℝ) - 1) / (p : ℝ) = 1 := by field_simp; ring
      rw [h1, Real.rpow_one]
    have hpow_nonneg : 0 ≤ (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) :=
      le_of_lt (Real.rpow_pos_of_pos hlogn_pos _)
    have h2 : C ≤ ε * (Real.log (n : ℝ)) ^ ((1 : ℝ) / (p : ℝ)) := by
      have h := (div_le_iff₀ hε).mp hCe_le
      linarith
    calc C * (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ))
        ≤ (ε * (Real.log (n : ℝ)) ^ ((1 : ℝ) / (p : ℝ))) *
          (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 hpow_nonneg
      _ = ε * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / (p : ℝ)) *
          (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ))) := by ring
      _ = ε * Real.log (n : ℝ) := by rw [hsplit]
  calc (k : ℝ) ≤ Real.exp (C * (Real.log (n : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ))) := hk_le
    _ ≤ Real.exp (ε * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hC_mul_le
    _ = (n : ℝ) ^ ε := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]

/-! ### Section 1 remarks: `p ≡ 2, 3 (mod 4)` and no monochromatic `K_p` -/

/-- Helper: the number of non-diagonal `Sym2` pairs inside a `p`-element `Finset S` is `p.choose 2`. -/
theorem ncard_clique_edges {n : ℕ} (S : Finset (Fin n)) :
    Set.ncard {e : Sym2 (Fin n) | ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S} = S.card.choose 2 := by
  let E : Finset (Sym2 (Fin n)) :=
    Finset.univ.filter fun e : Sym2 (Fin n) => ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S
  have hset : {e : Sym2 (Fin n) | ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S} = (E : Set (Sym2 (Fin n))) := by
    ext e; simp [E]
  rw [hset, Set.ncard_coe_finset]
  -- Bijection between `E` and `S.powersetCard 2`!
  rw [← Finset.card_powersetCard 2 S]
  refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
  · intro e he
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨hndiag, hsubS⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hndiag
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro w hw
        rw [Sym2.mem_toFinset] at hw
        exact hsubS w hw
      · rw [Sym2.toFinset_mk_eq, Finset.card_pair huv]
  · intro e₁ _ e₂ _ heq
    induction e₁ using Sym2.inductionOn with
    | _ a b =>
      induction e₂ using Sym2.inductionOn with
      | _ c d =>
        simp only [Sym2.toFinset_mk_eq] at heq
        have ha : a = c ∨ a = d := by
          have : a ∈ ({c, d} : Finset (Fin n)) := by rw [← heq]; simp
          simpa using this
        have hb : b = c ∨ b = d := by
          have : b ∈ ({c, d} : Finset (Fin n)) := by rw [← heq]; simp
          simpa using this
        have hc : c = a ∨ c = b := by
          have : c ∈ ({a, b} : Finset (Fin n)) := by rw [heq]; simp
          simpa using this
        have hd : d = a ∨ d = b := by
          have : d ∈ ({a, b} : Finset (Fin n)) := by rw [heq]; simp
          simpa using this
        rw [Sym2.eq_iff]
        rcases ha with rfl | rfl
        · rcases hb with rfl | rfl
          · rcases hd with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
        · rcases hb with rfl | rfl
          · exact Or.inr ⟨rfl, rfl⟩
          · rcases hc with rfl | rfl <;> exact Or.inr ⟨rfl, rfl⟩
  · intro P hP
    rw [Finset.mem_powersetCard] at hP
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hP.2
    refine ⟨s(u, v), ?_, ?_⟩
    · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rwa [Sym2.mk_isDiag_iff], fun w hw => hP.1 ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp
    · exact Sym2.toFinset_mk_eq

/-- **Section 1 remark (`arXiv:2612.11800`)**: Whenever `p % 4 = 2` or `p % 4 = 3` (equivalently
`Odd (p.choose 2)`), a single color suffices for a `K_p`-odd coloring of `K_n`. -/
theorem odd_ramsey_clique_one_color_of_odd_edges_proof (p n : ℕ) (hodd : Odd (p.choose 2)) :
    ∃ c : Sym2 (Fin n) → Fin 1, IsKpOddColoring p c := by
  refine ⟨fun _ => 0, ?_⟩
  intro S hS
  refine ⟨0, ?_⟩
  have heq : {e : Sym2 (Fin n) | ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ (fun _ => (0 : Fin 1)) e = 0} =
      {e : Sym2 (Fin n) | ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S} := by
    ext e; simp
  rw [heq, ncard_clique_edges, hS]
  exact hodd

/-- **Section 1 remark (`arXiv:2612.11800`)**: Whenever `Even (p.choose 2)` (equivalently
`p % 4 = 0` or `p % 4 = 1`), any `K_p`-odd coloring of `K_n` has no monochromatic copy of `K_p`. -/
theorem no_monochromatic_clique_of_odd_coloring_proof {n k : ℕ} (p : ℕ) (heven : Even (p.choose 2))
    (c : Sym2 (Fin n) → Fin k) (hc : IsKpOddColoring p c) :
    ∀ (S : Finset (Fin n)), S.card = p →
      ¬ ∃ col : Fin k, ∀ e : Sym2 (Fin n), ¬ e.IsDiag → (∀ v ∈ e, v ∈ S) → c e = col := by
  intro S hS ⟨col₀, hmono⟩
  obtain ⟨col₁, hodd⟩ := hc S hS
  by_cases hcol : col₁ = col₀
  · subst hcol
    have heq : {e : Sym2 (Fin n) | ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col₁} =
        {e : Sym2 (Fin n) | ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S} := by
      ext e
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hmono e h1 h2⟩⟩
    rw [heq, ncard_clique_edges, hS] at hodd
    exact (Nat.not_odd_iff_even.mpr heven) hodd
  · have hemp : {e : Sym2 (Fin n) | ¬ e.IsDiag ∧ (∀ v ∈ e, v ∈ S) ∧ c e = col₁} = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, h3⟩
      exact hcol (h3.symm.trans (hmono e h1 h2))
    rw [hemp, Set.ncard_empty] at hodd
    exact (Nat.not_odd_iff_even.mpr ⟨0, rfl⟩) hodd

end OddRamseyCliques
