module

public import OddRamseyCliques.Construction
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace OddRamseyCliques

open scoped Classical

/-! ### Partition refinement chain `(P_0, P_1, ..., P_r)` and `φ_k` -/

/-- One refinement step `φ_k(x) = z(x)_j` where `z(x) = applyPath π x ∈ Word m (h + 1)`. -/
structure RefineStep (m H : ℕ) where
  h : ℕ
  π : CoordPath m H (h + 1)
  j : Fin m

/-- The intermediate vector `z(x) ∈ Word m (s.h + 1)`. -/
@[expose] def RefineStep.z {m H : ℕ} (s : RefineStep m H) (x : Word m H) : Word m (s.h + 1) :=
  applyPath s.π x

/-- The coordinate value `φ(x) = z(x)_j ∈ Word m s.h`. -/
@[expose] def RefineStep.phi {m H : ℕ} (s : RefineStep m H) (x : Word m H) : Word m s.h :=
  s.z x s.j

/-- Two vertices `x, y ∈ A_H` belong to the same `P_k`-block iff all steps in `steps` agree on them. -/
@[expose] def sameBlock {m H : ℕ} (steps : List (RefineStep m H)) (x y : Word m H) : Prop :=
  ∀ s ∈ steps, s.phi x = s.phi y

theorem sameBlock_refl {m H : ℕ} (steps : List (RefineStep m H)) (x : Word m H) :
    sameBlock steps x x := fun _ _ => rfl

theorem sameBlock_symm {m H : ℕ} {steps : List (RefineStep m H)} {x y : Word m H}
    (h : sameBlock steps x y) : sameBlock steps y x := fun s hs => (h s hs).symm

theorem sameBlock_trans {m H : ℕ} {steps : List (RefineStep m H)} {x y z : Word m H}
    (h1 : sameBlock steps x y) (h2 : sameBlock steps y z) : sameBlock steps x z :=
  fun s hs => (h1 s hs).trans (h2 s hs)

theorem sameBlock_nil {m H : ℕ} (x y : Word m H) : sameBlock ([] : List (RefineStep m H)) x y :=
  fun _ h => by cases h

theorem sameBlock_cons {m H : ℕ} (s : RefineStep m H) (steps : List (RefineStep m H))
    (x y : Word m H) :
    sameBlock (s :: steps) x y ↔ s.phi x = s.phi y ∧ sameBlock steps x y := by
  simp [sameBlock]

theorem sameBlock_append {m H : ℕ} (l₁ l₂ : List (RefineStep m H)) (x y : Word m H) :
    sameBlock (l₁ ++ l₂) x y ↔ sameBlock l₁ x y ∧ sameBlock l₂ x y := by
  simp only [sameBlock, List.mem_append]
  constructor
  · intro h; exact ⟨fun s hs => h s (Or.inl hs), fun s hs => h s (Or.inr hs)⟩
  · rintro ⟨h1, h2⟩ s (hs | hs)
    · exact h1 s hs
    · exact h2 s hs

/-- Same-block membership is determined by the signed color `ĉ_H(x, y)` (whether every component
record along the chain is `★`). -/
theorem sameBlock_of_scol_eq {m H : ℕ} (steps : List (RefineStep m H)) {x y x' y' : Word m H}
    (heq : scol m H x y = scol m H x' y') :
    sameBlock steps x y ↔ sameBlock steps x' y' := by
  constructor <;> intro h s hs
  · have h1 : scol m s.h (s.phi x) (s.phi y) = scol m s.h (s.phi x') (s.phi y') := by
      simpa only [RefineStep.phi, RefineStep.z, applyPath] using scol_applyPath (s.π.snoc s.j) heq
    have hnone : scol m s.h (s.phi x) (s.phi y) = none := (scol_eq_none_iff _ _).mpr (h s hs)
    exact (scol_eq_none_iff _ _).mp (h1.symm.trans hnone)
  · have h1 : scol m s.h (s.phi x) (s.phi y) = scol m s.h (s.phi x') (s.phi y') := by
      simpa only [RefineStep.phi, RefineStep.z, applyPath] using scol_applyPath (s.π.snoc s.j) heq
    have hnone : scol m s.h (s.phi x') (s.phi y') = none := (scol_eq_none_iff _ _).mpr (h s hs)
    exact (scol_eq_none_iff _ _).mp (h1.trans hnone)

/-- A valid refinement step relative to `V` and `prev`:
(1) `s.z` has constant prefix `< s.j` on every `prev`-block, and
(2) `s.z` has constant prefix `< s.j` on every level set of `s.phi`. -/
@[expose] def ValidStep {m H : ℕ} (V : Finset (Word m H)) (prev : List (RefineStep m H))
    (s : RefineStep m H) : Prop :=
  (∀ x ∈ V, ∀ y ∈ V, sameBlock prev x y → ∀ i : Fin m, i < s.j → s.z x i = s.z y i) ∧
  (∀ x ∈ V, ∀ y ∈ V, s.phi x = s.phi y → ∀ i : Fin m, i < s.j → s.z x i = s.z y i)

/-- A list `steps` is a valid refinement chain on `V` if each `steps[k]` is valid relative to
`steps.take k`. -/
@[expose] def ValidChain {m H : ℕ} (V : Finset (Word m H)) (steps : List (RefineStep m H)) : Prop :=
  ∀ (k : ℕ) (hk : k < steps.length), ValidStep V (steps.take k) steps[k]

/-- Key descent lemma: if `V.card ≤ H + 1` and `prev` does not yet separate all vertices of `V`,
we can find a valid refinement step `s` that strictly separates some pair in the same `prev`-block. -/
theorem find_refine_step_aux {m H : ℕ} (V : Finset (Word m H)) (prev : List (RefineStep m H)) :
    ∀ (h : ℕ) (π : CoordPath m H h),
      (V.image (applyPath π)).card ≤ h + 1 →
      (∃ x ∈ V, ∃ y ∈ V, sameBlock prev x y ∧ applyPath π x ≠ applyPath π y) →
      ∃ s : RefineStep m H,
        ValidStep V prev s ∧
        ∃ x ∈ V, ∃ y ∈ V, sameBlock prev x y ∧ s.phi x ≠ s.phi y
  | 0, π, hcard, ⟨x, hx, y, hy, _, hne⟩ => by
    exfalso
    have hsub : ({applyPath π x, applyPath π y} : Finset (Word m 0)) ⊆ V.image (applyPath π) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_image_of_mem _ hx
      · exact Finset.mem_image_of_mem _ hy
    have h2 : 2 ≤ (V.image (applyPath π)).card := by
      calc 2 = ({applyPath π x, applyPath π y} : Finset (Word m 0)).card := (Finset.card_pair hne).symm
        _ ≤ (V.image (applyPath π)).card := Finset.card_le_card hsub
    omega
  | h + 1, π, hcard, ⟨x₀, hx₀, y₀, hy₀, hsb₀, hne₀⟩ => by
    let z : Word m H → Word m (h + 1) := applyPath π
    let J : Finset (Fin m) := Finset.univ.filter fun j : Fin m =>
      ∃ x ∈ V, ∃ y ∈ V, sameBlock prev x y ∧ z x j ≠ z y j
    have hJ : J.Nonempty := by
      have hne_fn : ∃ j : Fin m, z x₀ j ≠ z y₀ j := by
        by_contra hall
        push Not at hall
        exact hne₀ (funext hall)
      obtain ⟨j, hj⟩ := hne_fn
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, x₀, hx₀, y₀, hy₀, hsb₀, hj⟩⟩
    let j := J.min' hJ
    have hj_mem : ∃ x ∈ V, ∃ y ∈ V, sameBlock prev x y ∧ z x j ≠ z y j :=
      (Finset.mem_filter.mp (Finset.min'_mem J hJ)).2
    have hj_min : ∀ x ∈ V, ∀ y ∈ V, sameBlock prev x y → ∀ i : Fin m, i < j → z x i = z y i := by
      intro x hx y hy hsb i hi
      by_contra hne_i
      have himem : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, x, hx, y, hy, hsb, hne_i⟩
      exact not_lt_of_ge (Finset.min'_le J i himem) hi
    by_cases hgood : ∀ x ∈ V, ∀ y ∈ V, z x j = z y j → ∀ i : Fin m, i < j → z x i = z y i
    · exact ⟨⟨h, π, j⟩, ⟨hj_min, hgood⟩, hj_mem⟩
    · push Not at hgood
      obtain ⟨x₁, hx₁, y₁, hy₁, hjeq, i, _, hine⟩ := hgood
      have hzne : z x₁ ≠ z y₁ := fun heq => hine (congrFun heq i)
      -- Image under `π.snoc j` merges two distinct elements `z x₁ ≠ z y₁`, so card drops strictly!
      have himg_eq : V.image (applyPath (π.snoc j)) = (V.image z).image (fun w => w j) := by
        ext u
        simp only [Finset.mem_image, applyPath, z]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨applyPath π x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      have hcard_lt : (V.image (applyPath (π.snoc j))).card < (V.image z).card := by
        rw [himg_eq]
        have hmem1 : z x₁ ∈ V.image z := Finset.mem_image_of_mem z hx₁
        have hmem2 : z y₁ ∈ V.image z := Finset.mem_image_of_mem z hy₁
        have herase_eq : ((V.image z).erase (z y₁)).image (fun w => w j) =
            (V.image z).image (fun w => w j) := by
          apply Finset.Subset.antisymm
          · exact Finset.image_subset_image (Finset.erase_subset _ _)
          · intro u hu
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
            by_cases hwy : w = z y₁
            · subst hwy
              exact Finset.mem_image.mpr ⟨z x₁, Finset.mem_erase.mpr ⟨hzne, hmem1⟩, hjeq⟩
            · exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwy, hw⟩, rfl⟩
        rw [← herase_eq]
        calc (((V.image z).erase (z y₁)).image (fun w => w j)).card
            ≤ ((V.image z).erase (z y₁)).card := Finset.card_image_le
          _ < (V.image z).card := Finset.card_erase_lt_of_mem hmem2
      have hcard_le : (V.image (applyPath (π.snoc j))).card ≤ h + 1 :=
        Nat.le_of_lt_succ (lt_of_lt_of_le hcard_lt hcard)
      exact find_refine_step_aux V prev h (π.snoc j) hcard_le (by simpa only [applyPath, z] using hj_mem)

theorem build_valid_chain_aux {m H : ℕ} (V : Finset (Word m H)) (hV : V.card ≤ H + 1) :
    ∀ (N : ℕ) (steps : List (RefineStep m H)),
      ValidChain V steps →
      ((V ×ˢ V).filter fun p => p.1 ≠ p.2 ∧ sameBlock steps p.1 p.2).card ≤ N →
      ∃ full : List (RefineStep m H),
        ValidChain V full ∧ ∀ x ∈ V, ∀ y ∈ V, sameBlock full x y → x = y
  | 0, steps, hvc, hN => by
    refine ⟨steps, hvc, ?_⟩
    intro x hx y hy hsb
    by_contra hne
    have hmem : (x, y) ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2 ∧ sameBlock steps p.1 p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne, hsb⟩
    have hpos : 0 < ((V ×ˢ V).filter fun p => p.1 ≠ p.2 ∧ sameBlock steps p.1 p.2).card :=
      Finset.card_pos.mpr ⟨(x, y), hmem⟩
    omega
  | N + 1, steps, hvc, hN => by
    by_cases hdisc : ∀ x ∈ V, ∀ y ∈ V, sameBlock steps x y → x = y
    · exact ⟨steps, hvc, hdisc⟩
    · push Not at hdisc
      obtain ⟨x₀, hx₀, y₀, hy₀, hsb₀, hne₀⟩ := hdisc
      have himg_le : (V.image (applyPath (CoordPath.nil : CoordPath m H H))).card ≤ H + 1 := by
        calc (V.image (applyPath CoordPath.nil)).card ≤ V.card := Finset.card_image_le
          _ ≤ H + 1 := hV
      obtain ⟨s, hs_valid, x₁, hx₁, y₁, hy₁, hsb₁, hphi_ne⟩ :=
        find_refine_step_aux V steps H CoordPath.nil himg_le ⟨x₀, hx₀, y₀, hy₀, hsb₀, by simpa only [applyPath] using hne₀⟩
      have hvc' : ValidChain V (steps ++ [s]) := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < steps.length
        · have htake : (steps ++ [s]).take k = steps.take k := by
            rw [List.take_append_of_le_length (le_of_lt hlt)]
          have hget : (steps ++ [s])[k] = steps[k] := List.getElem_append_left hlt
          rw [htake, hget]
          exact hvc k hlt
        · have hkeq : k = steps.length := by omega
          subst hkeq
          have htake : (steps ++ [s]).take steps.length = steps := by
            rw [List.take_left]
          have hget : (steps ++ [s])[steps.length] = s := by simp
          rw [htake, hget]
          exact hs_valid
      have hsub : ((V ×ˢ V).filter fun p => p.1 ≠ p.2 ∧ sameBlock (steps ++ [s]) p.1 p.2) ⊂
          ((V ×ˢ V).filter fun p => p.1 ≠ p.2 ∧ sameBlock steps p.1 p.2) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro p hp
          simp only [Finset.mem_filter, sameBlock_append] at hp ⊢
          exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
        · intro heq
          have hmem : (x₁, y₁) ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2 ∧ sameBlock steps p.1 p.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx₁, hy₁⟩,
              fun h => hphi_ne (by dsimp only at h; rw [h]), hsb₁⟩
          rw [← heq] at hmem
          have hsb' := (Finset.mem_filter.mp hmem).2.2
          exact hphi_ne (hsb' s (by simp))
      have hlt_card := Finset.card_lt_card hsub
      exact build_valid_chain_aux V hV N (steps ++ [s]) hvc' (by omega)

theorem build_valid_chain {m H : ℕ} (V : Finset (Word m H)) (hV : V.card ≤ H + 1) :
    ∃ steps : List (RefineStep m H),
      ValidChain V steps ∧ ∀ x ∈ V, ∀ y ∈ V, sameBlock steps x y → x = y :=
  build_valid_chain_aux V hV _ [] (fun _ hk => by simp at hk) (le_refl _)

/-! ### Edge counting and parity helpers -/

/-- Number of unordered edges `{x, y}` on `T` belonging to `F`, counted as ordered pairs
`(x, y) ∈ T ×ˢ T` with `wordLT m H x y`. -/
@[expose] noncomputable def edgeCount {m H : ℕ} (T : Finset (Word m H))
    (F : Word m H → Word m H → Prop) : ℕ :=
  ((T ×ˢ T).filter fun p => wordLT m H p.1 p.2 ∧ F p.1 p.2).card

/-- For a symmetric graph `F` whose edges on `T` all join disjoint subsets `L, R` of `T`,
the unordered edge count equals the directed pair count from `T ∩ L` to `T ∩ R`. -/
theorem edgeCount_bipartite {m H : ℕ} {T : Finset (Word m H)}
    {F : Word m H → Word m H → Prop} {L R : Word m H → Prop}
    (hF_symm : ∀ x y, F x y → F y x)
    (hdisj : ∀ x ∈ T, ¬ (L x ∧ R x))
    (hbip : ∀ x ∈ T, ∀ y ∈ T, F x y → (L x ∧ R y) ∨ (R x ∧ L y)) :
    edgeCount T F = (((T.filter L) ×ˢ (T.filter R)).filter fun p => F p.1 p.2).card := by
  unfold edgeCount
  symm
  refine Finset.card_bij
    (fun p _ => if wordLT m H p.1 p.2 then (p.1, p.2) else (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    rcases hp with ⟨⟨⟨hxT, hxL⟩, ⟨hyT, hyR⟩⟩, hFxy⟩
    have hne : x ≠ y := fun heq => hdisj x hxT ⟨hxL, heq ▸ hyR⟩
    split_ifs with hlt
    · exact ⟨⟨hxT, hyT⟩, hlt, hFxy⟩
    · have hgt : wordLT m H y x := by
        rcases wordLT_trichotomy m H x y with h1 | h2 | h3
        · exact absurd h1 hlt
        · exact absurd h2 hne
        · exact h3
      exact ⟨⟨hyT, hxT⟩, hgt, hF_symm x y hFxy⟩
  · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    rcases hp₁ with ⟨⟨⟨hx₁T, hx₁L⟩, ⟨hy₁T, hy₁R⟩⟩, _⟩
    rcases hp₂ with ⟨⟨⟨hx₂T, hx₂L⟩, ⟨hy₂T, hy₂R⟩⟩, _⟩
    split_ifs at heq with h1 h2
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
    · rcases Prod.mk.inj heq with ⟨h1e, h2e⟩; subst h1e; subst h2e; exact absurd ⟨hx₁L, hy₂R⟩ (hdisj x₁ hx₁T)
    · rcases Prod.mk.inj heq with ⟨h1e, h2e⟩; subst h1e; subst h2e; exact absurd ⟨hx₂L, hy₁R⟩ (hdisj y₁ hy₁T)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab
    rcases hab with ⟨⟨haT, hbT⟩, hlt, hFab⟩
    rcases hbip a haT b hbT hFab with ⟨haL, hbR⟩ | ⟨haR, hbL⟩
    · refine ⟨(a, b), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨haT, haL⟩, ⟨hbT, hbR⟩⟩, hFab⟩
      · simp only [hlt, ↓reduceIte]
    · have hnot : ¬ wordLT m H b a := fun hgt => wordLT_asymm m H hlt hgt
      refine ⟨(b, a), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hbT, hbL⟩, ⟨haT, haR⟩⟩, hF_symm a b hFab⟩
      · simp only [hnot, ↓reduceIte]

/-- A sum of even natural numbers is even. -/
theorem even_sum_of_forall_even {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

/-- If `∑ x ∈ s, f x` is even and `f a` is odd for some `a ∈ s`, then some `b ∈ s`, `b ≠ a`,
also has `f b` odd. -/
theorem exists_other_odd_of_even_sum {ι : Type*} {s : Finset ι} {f : ι → ℕ} {a : ι}
    (ha : a ∈ s) (hsum : Even (∑ x ∈ s, f x)) (hodd : Odd (f a)) :
    ∃ b ∈ s, b ≠ a ∧ Odd (f b) := by
  by_contra hnone
  push Not at hnone
  have hev_rest : Even (∑ x ∈ s.erase a, f x) := by
    apply even_sum_of_forall_even
    intro x hx
    rw [Finset.mem_erase] at hx
    exact Nat.not_odd_iff_even.mp (hnone x hx.2 hx.1)
  have hsplit : ∑ x ∈ s, f x = f a + ∑ x ∈ s.erase a, f x := (Finset.add_sum_erase s f ha).symm
  rw [hsplit] at hsum
  rcases hsum with ⟨k, hk⟩
  rcases hev_rest with ⟨r, hr⟩
  rcases hodd with ⟨q, hq⟩
  omega

/-- A subgraph `F` of `K_V` is a union of `c_H`-color classes on `V`. -/
@[expose] def IsUnionOfColorClasses {m H : ℕ} (V : Finset (Word m H))
    (F : Word m H → Word m H → Prop) : Prop :=
  (∀ x y, F x y → F y x) ∧
  (∀ x, ¬ F x x) ∧
  (∀ x ∈ V, ∀ y ∈ V, ∀ x' ∈ V, ∀ y' ∈ V,
    (hne : x ≠ y) → (hne' : x' ≠ y') →
    colEdge x y hne = colEdge x' y' hne' → F x y → F x' y')

/-- Convenience: `F` is a union of color classes if it is preserved whenever `wordLT x y`,
`wordLT x' y'`, and `scol m H x y = scol m H x' y'`. -/
theorem isUnionOfColorClasses_of_scol {m H : ℕ} {V : Finset (Word m H)}
    {F : Word m H → Word m H → Prop}
    (hSymm : ∀ x y, F x y → F y x)
    (hIrrefl : ∀ x, ¬ F x x)
    (hPres : ∀ x ∈ V, ∀ y ∈ V, ∀ x' ∈ V, ∀ y' ∈ V,
      scol m H x y = scol m H x' y' → F x y → F x' y') :
    IsUnionOfColorClasses V F := by
  refine ⟨hSymm, hIrrefl, ?_⟩
  intro x hx y hy x' hx' y' hy' hne hne' hcol hFxy
  rcases wordLT_trichotomy m H x y with h1 | h1 | h1
  · rcases wordLT_trichotomy m H x' y' with h2 | h2 | h2
    · have hsc : scol m H x y = scol m H x' y' := by
        rw [scol_of_lt h1, scol_of_lt h2]
        rw [colEdge_of_lt h1, colEdge_of_lt h2] at hcol
        rw [hcol]
      exact hPres x hx y hy x' hx' y' hy' hsc hFxy
    · exact absurd h2 hne'
    · have hsc : scol m H x y = scol m H y' x' := by
        rw [scol_of_lt h1, scol_of_lt h2]
        rw [colEdge_of_lt h1, colEdge_symm hne', colEdge_of_lt h2] at hcol
        rw [hcol]
      exact hSymm y' x' (hPres x hx y hy y' hy' x' hx' hsc hFxy)
  · exact absurd h1 hne
  · rcases wordLT_trichotomy m H x' y' with h2 | h2 | h2
    · have hsc : scol m H y x = scol m H x' y' := by
        rw [scol_of_lt h1, scol_of_lt h2]
        rw [colEdge_symm hne, colEdge_of_lt h1, colEdge_of_lt h2] at hcol
        rw [hcol]
      exact hPres y hy x hx x' hx' y' hy' hsc (hSymm x y hFxy)
    · exact absurd h2 hne'
    · have hsc : scol m H y x = scol m H y' x' := by
        rw [scol_of_lt h1, scol_of_lt h2]
        rw [colEdge_symm hne, colEdge_of_lt h1, colEdge_symm hne', colEdge_of_lt h2] at hcol
        rw [hcol]
      exact hSymm y' x' (hPres y hy x hx y' hy' x' hx' hsc (hSymm x y hFxy))

/-! ### Claim 2.2 (`clm:partition-parity`) -/

/-- **Claim 2.2 (`arXiv:2612.11800`)**: For every `k ≤ steps.length` and every `T ⊆ V` with
`2 ≤ T.card` meeting each `P_k`-block at most once, there is a union `F` of original color
classes on `V` such that `F[T]` has an odd number of edges, `F` is constant on pairs of
`P_k`-blocks, and every edge of `F` joins two distinct level sets of some `φ_ℓ` (`ℓ < k`). -/
theorem claim_partition_parity {m H : ℕ} {V : Finset (Word m H)}
    {steps : List (RefineStep m H)} (hvc : ValidChain V steps) :
    ∀ (k : ℕ) (hk : k ≤ steps.length),
    ∀ T : Finset (Word m H), T ⊆ V → 2 ≤ T.card →
      (∀ x ∈ T, ∀ y ∈ T, sameBlock (steps.take k) x y → x = y) →
      ∃ F : Word m H → Word m H → Prop,
        IsUnionOfColorClasses V F ∧
        Odd (edgeCount T F) ∧
        (∀ x₁ ∈ V, ∀ x₂ ∈ V, ∀ y₁ ∈ V, ∀ y₂ ∈ V,
          sameBlock (steps.take k) x₁ x₂ → sameBlock (steps.take k) y₁ y₂ →
          (F x₁ y₁ ↔ F x₂ y₂)) ∧
        (∃ (l : ℕ) (hl : l < k) (u v : Word m (steps[l]'(by omega)).h),
          u ≠ v ∧
          ∀ x ∈ V, ∀ y ∈ V, F x y →
            ((steps[l]'(by omega)).phi x = u ∧ (steps[l]'(by omega)).phi y = v) ∨
            ((steps[l]'(by omega)).phi x = v ∧ (steps[l]'(by omega)).phi y = u))
  | 0, _, T, _, hT2, huniq => by
    exfalso
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    exact hne (huniq x hx y hy (by simp [sameBlock_nil]))
  | k + 1, hk, T, hTV, hT2, huniq => by
    have hk_lt : k < steps.length := by omega
    let prev := steps.take k
    let sk := steps[k]'hk_lt
    let curr := steps.take (k + 1)
    have hcurr_eq : curr = prev ++ [sk] := by
      simp only [curr, prev, sk]
      exact List.take_succ_eq_append_getElem hk_lt
    have hsame_curr : ∀ x y, sameBlock curr x y ↔ sameBlock prev x y ∧ sk.phi x = sk.phi y := by
      intro x y; rw [hcurr_eq, sameBlock_append]; simp [sameBlock]
    have hsk_valid : ValidStep V prev sk := hvc k hk_lt
    -- Old blocks: for each `x ∈ V`, its `prev`-block in `T` is `T.filter (sameBlock prev x)`
    let oldBlock (x : Word m H) : Finset (Word m H) := T.filter fun y => sameBlock prev x y
    let oddVerts : Finset (Word m H) := T.filter fun x => Odd (oldBlock x).card
    -- Case 1: At least two distinct `prev`-blocks meet `T` in an odd number of vertices
    by_cases hcase1 : ∃ x ∈ oddVerts, ∃ y ∈ oddVerts, ¬ sameBlock prev x y
    · -- Pick one representative from each odd `prev`-block (canonical: minimum under `wordLT`!)
      let reps : Finset (Word m H) := oddVerts.filter fun x =>
        ∀ y ∈ oddVerts, sameBlock prev x y → x = y ∨ wordLT m H x y
      have hreps_sub_odd : reps ⊆ oddVerts := Finset.filter_subset _ _
      have hreps_sub_T : reps ⊆ T := Finset.Subset.trans hreps_sub_odd (Finset.filter_subset _ _)
      have hreps_sub_V : reps ⊆ V := Finset.Subset.trans hreps_sub_T hTV
      -- Helper: every `x ∈ oddVerts` has a unique representative in `reps` in the same `prev`-block
      have hex_rep : ∀ x ∈ oddVerts, ∃ r ∈ reps, sameBlock prev x r := by
        intro x hx
        let B := oddVerts.filter (sameBlock prev x)
        have hBne : B.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, sameBlock_refl prev x⟩⟩
        -- Find minimum element of `B` under `wordLT` by induction on `B`
        have hmin : ∀ (S : Finset (Word m H)), S.Nonempty →
            ∃ r ∈ S, ∀ y ∈ S, r = y ∨ wordLT m H r y := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro h; exact absurd h Finset.not_nonempty_empty
          | insert a s ha ih =>
            intro _
            by_cases hs : s.Nonempty
            · obtain ⟨r, hr, hrm⟩ := ih hs
              rcases wordLT_trichotomy m H a r with hlt | rfl | hgt
              · refine ⟨a, Finset.mem_insert_self a s, fun y hy => ?_⟩
                rcases Finset.mem_insert.mp hy with rfl | hys
                · exact Or.inl rfl
                · rcases hrm y hys with rfl | hlt'
                  · exact Or.inr hlt
                  · exact Or.inr (wordLT_trans m H hlt hlt')
              · exact absurd hr ha
              · refine ⟨r, Finset.mem_insert_of_mem hr, fun y hy => ?_⟩
                rcases Finset.mem_insert.mp hy with rfl | hys
                · exact Or.inr hgt
                · exact hrm y hys
            · rw [Finset.not_nonempty_iff_eq_empty] at hs
              subst hs
              exact ⟨a, Finset.mem_singleton_self a, fun y hy => Or.inl (Finset.mem_singleton.mp hy).symm⟩
        obtain ⟨r, hrB, hrmin⟩ := hmin B hBne
        have hr_mem := Finset.mem_filter.mp hrB
        refine ⟨r, Finset.mem_filter.mpr ⟨hr_mem.1, ?_⟩, hr_mem.2⟩
        intro y hy hsb
        exact hrmin y (Finset.mem_filter.mpr ⟨hy, sameBlock_trans hr_mem.2 hsb⟩)
      have hreps_uniq : ∀ x ∈ reps, ∀ y ∈ reps, sameBlock prev x y → x = y := by
        intro x hx y hy hsb
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        rcases hx'.2 y hy'.1 hsb with rfl | h1
        · rfl
        · rcases hy'.2 x hx'.1 (sameBlock_symm hsb) with rfl | h2
          · rfl
          · exact absurd h2 (fun h => wordLT_asymm m H h1 h)
      have hreps_ge2 : 2 ≤ reps.card := by
        obtain ⟨x, hx, y, hy, hnsb⟩ := hcase1
        obtain ⟨rx, hrx, hsx⟩ := hex_rep x hx
        obtain ⟨ry, hry, hsy⟩ := hex_rep y hy
        have hne : rx ≠ ry := fun heq => hnsb (sameBlock_trans hsx (heq ▸ sameBlock_symm hsy))
        exact Finset.one_lt_card.mpr ⟨rx, hrx, ry, hry, hne⟩
      -- Apply IH to `reps` at level `k`!
      obtain ⟨F, hF_union, hF_odd, hF_const, l, hl, u, v, huv, hF_bip⟩ :=
        claim_partition_parity hvc k (by omega) reps hreps_sub_V hreps_ge2 hreps_uniq
      -- Note: `F` has no edges inside any `prev`-block (since `u ≠ v` and `l < k`!)
      have hF_no_intra : ∀ x ∈ V, ∀ y ∈ V, sameBlock prev x y → ¬ F x y := by
        intro x hx y hy hsb hFxy
        have hsl : steps[l]'(by omega) ∈ prev := by
          simp only [prev]
          rw [List.mem_iff_getElem]
          refine ⟨l, by simp [List.length_take]; omega, by simp⟩
        have hpeq : (steps[l]'(by omega)).phi x = (steps[l]'(by omega)).phi y := hsb _ hsl
        rcases hF_bip x hx y hy hFxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact huv (h1.symm.trans (hpeq.trans h2))
        · exact huv (h2.symm.trans (hpeq.symm.trans h1))
      -- Show `edgeCount T F` has the SAME parity as `edgeCount reps F`!
      -- Use `edgeCount_bipartite` with `L := (steps[l].phi · = u)` and `R := (steps[l].phi · = v)`!
      let L : Word m H → Prop := fun x => (steps[l]'(by omega)).phi x = u
      let R : Word m H → Prop := fun x => (steps[l]'(by omega)).phi x = v
      have hdisj_LR : ∀ x, ¬ (L x ∧ R x) := fun _ ⟨h1, h2⟩ => huv (h1.symm.trans h2)
      have hEC_T : edgeCount T F = (((T.filter L) ×ˢ (T.filter R)).filter fun p => F p.1 p.2).card :=
        edgeCount_bipartite hF_union.1 (fun x _ => hdisj_LR x)
          (fun x hx y hy hFxy => hF_bip x (hTV hx) y (hTV hy) hFxy)
      have hEC_reps : edgeCount reps F =
          (((reps.filter L) ×ˢ (reps.filter R)).filter fun p => F p.1 p.2).card :=
        edgeCount_bipartite hF_union.1 (fun x _ => hdisj_LR x)
          (fun x hx y hy hFxy => hF_bip x (hreps_sub_V hx) y (hreps_sub_V hy) hFxy)
      -- Partition `T.filter L` and `T.filter R` by `prev`-blocks (canonical min rep in `T`!)
      let allReps : Finset (Word m H) := T.filter fun x =>
        ∀ y ∈ T, sameBlock prev x y → x = y ∨ wordLT m H x y
      have hallReps_sub : allReps ⊆ T := Finset.filter_subset _ _
      have hallReps_uniq : ∀ x ∈ allReps, ∀ y ∈ allReps, sameBlock prev x y → x = y := by
        intro x hx y hy hsb
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        rcases hx'.2 y hy'.1 hsb with rfl | h1
        · rfl
        · rcases hy'.2 x hx'.1 (sameBlock_symm hsb) with rfl | h2
          · rfl
          · exact absurd h2 (fun h => wordLT_asymm m H h1 h)
      have hex_allRep : ∀ x ∈ T, ∃ r ∈ allReps, sameBlock prev x r := by
        intro x hx
        let B := T.filter (sameBlock prev x)
        have hBne : B.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, sameBlock_refl prev x⟩⟩
        have hmin : ∀ (S : Finset (Word m H)), S.Nonempty →
            ∃ r ∈ S, ∀ y ∈ S, r = y ∨ wordLT m H r y := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro h; exact absurd h Finset.not_nonempty_empty
          | insert a s ha ih =>
            intro _
            by_cases hs : s.Nonempty
            · obtain ⟨r, hr, hrm⟩ := ih hs
              rcases wordLT_trichotomy m H a r with hlt | rfl | hgt
              · refine ⟨a, Finset.mem_insert_self a s, fun y hy => ?_⟩
                rcases Finset.mem_insert.mp hy with rfl | hys
                · exact Or.inl rfl
                · rcases hrm y hys with rfl | hlt'
                  · exact Or.inr hlt
                  · exact Or.inr (wordLT_trans m H hlt hlt')
              · exact absurd hr ha
              · refine ⟨r, Finset.mem_insert_of_mem hr, fun y hy => ?_⟩
                rcases Finset.mem_insert.mp hy with rfl | hys
                · exact Or.inr hgt
                · exact hrm y hys
            · rw [Finset.not_nonempty_iff_eq_empty] at hs
              subst hs
              exact ⟨a, Finset.mem_singleton_self a, fun y hy => Or.inl (Finset.mem_singleton.mp hy).symm⟩
        obtain ⟨r, hrB, hrmin⟩ := hmin B hBne
        have hr_mem := Finset.mem_filter.mp hrB
        refine ⟨r, Finset.mem_filter.mpr ⟨hr_mem.1, ?_⟩, hr_mem.2⟩
        intro y hy hsb
        exact hrmin y (Finset.mem_filter.mpr ⟨hy, sameBlock_trans hr_mem.2 hsb⟩)
      -- Notice `reps = allReps.filter (fun r => Odd (oldBlock r).card)`!
      have hreps_eq : reps = allReps.filter (fun r => Odd (oldBlock r).card) := by
        ext r
        simp only [reps, allReps, oddVerts, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hrT, hrOdd⟩, hrMin⟩
          refine ⟨⟨hrT, fun y hyT hsb => ?_⟩, hrOdd⟩
          have hyOdd : Odd (oldBlock y).card := by
            have hBeq : oldBlock y = oldBlock r := by
              ext z; simp only [oldBlock, Finset.mem_filter]
              exact ⟨fun ⟨hz, h1⟩ => ⟨hz, sameBlock_trans hsb h1⟩,
                     fun ⟨hz, h1⟩ => ⟨hz, sameBlock_trans (sameBlock_symm hsb) h1⟩⟩
            rw [hBeq]; exact hrOdd
          exact hrMin y ⟨hyT, hyOdd⟩ hsb
        · rintro ⟨⟨hrT, hrMin⟩, hrOdd⟩
          exact ⟨⟨hrT, hrOdd⟩, fun y hy hsb => hrMin y hy.1 hsb⟩
      -- Every `(x, y) ∈ (T.filter L ×ˢ T.filter R).filter F` maps to unique `(rx, ry) ∈ (allReps.filter L ×ˢ allReps.filter R).filter F`
      -- with fiber size `(oldBlock rx).card * (oldBlock ry).card`!
      have hL_const : ∀ x y, sameBlock prev x y → (L x ↔ L y) := by
        intro x y hsb
        have hsl : steps[l]'(by omega) ∈ prev := by
          simp only [prev]; rw [List.mem_iff_getElem]
          exact ⟨l, by simp [List.length_take]; omega, by simp⟩
        have hpeq := hsb _ hsl
        simp only [L, hpeq]
      have hR_const : ∀ x y, sameBlock prev x y → (R x ↔ R y) := by
        intro x y hsb
        have hsl : steps[l]'(by omega) ∈ prev := by
          simp only [prev]; rw [List.mem_iff_getElem]
          exact ⟨l, by simp [List.length_take]; omega, by simp⟩
        have hpeq := hsb _ hsl
        simp only [R, hpeq]
      have hcard_T_sum : (((T.filter L) ×ˢ (T.filter R)).filter fun p => F p.1 p.2).card =
          ∑ p ∈ ((allReps.filter L) ×ˢ (allReps.filter R)).filter (fun p => F p.1 p.2),
            (oldBlock p.1).card * (oldBlock p.2).card := by
        -- Fiber map: assign each `x ∈ T` its unique `allReps` representative
        let repOf (x : Word m H) : Word m H :=
          if h : x ∈ T then (hex_allRep x h).choose else x
        have hrepOf_mem : ∀ x ∈ T, repOf x ∈ allReps := fun x hx => by
          simp only [repOf, hx, ↓reduceDIte]; exact (hex_allRep x hx).choose_spec.1
        have hrepOf_sb : ∀ x ∈ T, sameBlock prev x (repOf x) := fun x hx => by
          simp only [repOf, hx, ↓reduceDIte]; exact (hex_allRep x hx).choose_spec.2
        have hrepOf_eq : ∀ x ∈ T, ∀ r ∈ allReps, sameBlock prev x r ↔ repOf x = r := by
          intro x hx r hr
          constructor
          · intro hsb
            exact hallReps_uniq (repOf x) (hrepOf_mem x hx) r hr
              (sameBlock_trans (sameBlock_symm (hrepOf_sb x hx)) hsb)
          · rintro rfl; exact hrepOf_sb x hx
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun p : Word m H × Word m H => (repOf p.1, repOf p.2))
          (t := ((allReps.filter L) ×ˢ (allReps.filter R)).filter (fun p => F p.1 p.2))]
        · apply Finset.sum_congr rfl
          intro ⟨r₁, r₂⟩ hr
          simp only [Finset.mem_filter, Finset.mem_product] at hr
          rcases hr with ⟨⟨⟨hr₁A, hr₁L⟩, ⟨hr₂A, hr₂R⟩⟩, hFr⟩
          have hfib : (((T.filter L) ×ˢ (T.filter R)).filter fun p => F p.1 p.2).filter
              (fun p => (repOf p.1, repOf p.2) = (r₁, r₂)) = oldBlock r₁ ×ˢ oldBlock r₂ := by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq, oldBlock]
            constructor
            · rintro ⟨⟨⟨⟨hxT, _⟩, ⟨hyT, _⟩⟩, _⟩, hx1, hy2⟩
              exact ⟨⟨hxT, sameBlock_symm ((hrepOf_eq x hxT r₁ hr₁A).mpr hx1)⟩,
                     ⟨hyT, sameBlock_symm ((hrepOf_eq y hyT r₂ hr₂A).mpr hy2)⟩⟩
            · rintro ⟨⟨hxT, hsb1⟩, ⟨hyT, hsb2⟩⟩
              have hxL : L x := (hL_const r₁ x hsb1).mp hr₁L
              have hyR : R y := (hR_const r₂ y hsb2).mp hr₂R
              have hFxy : F x y :=
                (hF_const r₁ (hTV (hallReps_sub hr₁A)) x (hTV hxT)
                  r₂ (hTV (hallReps_sub hr₂A)) y (hTV hyT) hsb1 hsb2).mp hFr
              exact ⟨⟨⟨⟨hxT, hxL⟩, ⟨hyT, hyR⟩⟩, hFxy⟩,
                (hrepOf_eq x hxT r₁ hr₁A).mp (sameBlock_symm hsb1),
                (hrepOf_eq y hyT r₂ hr₂A).mp (sameBlock_symm hsb2)⟩
          rw [hfib, Finset.card_product]
        · intro p hp
          rcases p with ⟨x, y⟩
          have hp' := Finset.mem_filter.mp hp
          have hprod := Finset.mem_product.mp hp'.1
          have hx' := Finset.mem_filter.mp hprod.1
          have hy' := Finset.mem_filter.mp hprod.2
          rcases hx' with ⟨hxT, hxL⟩
          rcases hy' with ⟨hyT, hyR⟩
          have hFxy := hp'.2
          have hr₁ := hrepOf_mem x hxT
          have hr₂ := hrepOf_mem y hyT
          have hs1 := hrepOf_sb x hxT
          have hs2 := hrepOf_sb y hyT
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hr₁, (hL_const x _ hs1).mp hxL⟩,
             Finset.mem_filter.mpr ⟨hr₂, (hR_const y _ hs2).mp hyR⟩⟩,
            (hF_const x (hTV hxT) _ (hTV (hallReps_sub hr₁))
              y (hTV hyT) _ (hTV (hallReps_sub hr₂)) hs1 hs2).mp hFxy⟩
      -- Compare parity mod 2: a term `(oldBlock p.1).card * (oldBlock p.2).card` is odd iff `p ∈ (reps.filter L ×ˢ reps.filter R).filter F`!
      have hmod2 : edgeCount T F % 2 = edgeCount reps F % 2 := by
        rw [hEC_T, hEC_reps, hcard_T_sum]
        let S := ((allReps.filter L) ×ˢ (allReps.filter R)).filter (fun p => F p.1 p.2)
        let S_odd := ((reps.filter L) ×ˢ (reps.filter R)).filter (fun p => F p.1 p.2)
        have hSsub : S_odd ⊆ S := by
          intro p hp
          simp only [S_odd, S, hreps_eq, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨⟨hp.1.1.1.1, hp.1.1.2⟩, ⟨hp.1.2.1.1, hp.1.2.2⟩⟩, hp.2⟩
        have hsplit := (Finset.sum_sdiff hSsub (f := fun p : Word m H × Word m H =>
          (oldBlock p.1).card * (oldBlock p.2).card)).symm
        have hev_sdiff : Even (∑ p ∈ S \ S_odd, (oldBlock p.1).card * (oldBlock p.2).card) := by
          apply even_sum_of_forall_even
          intro ⟨r₁, r₂⟩ hp
          rw [Finset.mem_sdiff] at hp
          simp only [S, S_odd, hreps_eq, Finset.mem_filter, Finset.mem_product] at hp
          by_cases h1 : Odd (oldBlock r₁).card
          · by_cases h2 : Odd (oldBlock r₂).card
            · exfalso; apply hp.2
              exact ⟨⟨⟨⟨hp.1.1.1.1, h1⟩, hp.1.1.1.2⟩, ⟨⟨hp.1.1.2.1, h2⟩, hp.1.1.2.2⟩⟩, hp.1.2⟩
            · exact Even.mul_left (Nat.not_odd_iff_even.mp h2) _
          · exact Even.mul_right (Nat.not_odd_iff_even.mp h1) _
        have hodd_sum : (∑ p ∈ S_odd, (oldBlock p.1).card * (oldBlock p.2).card) % 2 = S_odd.card % 2 := by
          rw [Finset.sum_nat_mod, Finset.card_eq_sum_ones, Finset.sum_nat_mod]
          congr 1
          apply Finset.sum_congr rfl
          intro ⟨r₁, r₂⟩ hp
          simp only [S_odd, hreps_eq, Finset.mem_filter, Finset.mem_product] at hp
          have h1 : (oldBlock r₁).card % 2 = 1 := Nat.odd_iff.mp hp.1.1.1.2
          have h2 : (oldBlock r₂).card % 2 = 1 := Nat.odd_iff.mp hp.1.2.1.2
          rw [Nat.mul_mod, h1, h2]
        rw [hsplit, Nat.add_mod, Nat.even_iff.mp hev_sdiff, zero_add, Nat.mod_mod, hodd_sum]
      have hF_odd_T : Odd (edgeCount T F) := by
        rw [Nat.odd_iff, hmod2, ← Nat.odd_iff]; exact hF_odd
      refine ⟨F, hF_union, hF_odd_T, ?_, l, by omega, u, v, huv, hF_bip⟩
      intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ h1 h2
      exact hF_const x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
        ((hsame_curr x₁ x₂).mp h1).1 ((hsame_curr y₁ y₂).mp h2).1
    · -- At most one `prev`-block meets `T` in an odd number of vertices!
      push Not at hcase1
      -- Case 2 vs Case 3: Does some level set of `sk.phi` contain ≥ 2 vertices of `T`?
      by_cases hcase3 : ∃ a : Word m sk.h, 2 ≤ (T.filter fun x => sk.phi x = a).card
      · -- Case 3: `C = {x | sk.phi x = a}` has `|T ∩ C| ≥ 2`!
        obtain ⟨a, ha2⟩ := hcase3
        let TC := T.filter fun x => sk.phi x = a
        have hTC_sub_T : TC ⊆ T := Finset.filter_subset _ _
        have hTC_sub_V : TC ⊆ V := Finset.Subset.trans hTC_sub_T hTV
        have hTC_uniq : ∀ x ∈ TC, ∀ y ∈ TC, sameBlock prev x y → x = y := by
          intro x hx y hy hsb
          have hx' := Finset.mem_filter.mp hx
          have hy' := Finset.mem_filter.mp hy
          exact huniq x hx'.1 y hy'.1 ((hsame_curr x y).mpr ⟨hsb, hx'.2.trans hy'.2.symm⟩)
        -- Apply IH to `TC` at level `k`!
        obtain ⟨F, hF_union, hF_odd_TC, hF_const, l, hl, u₀, v₀, huv₀, hF_bip₀⟩ :=
          claim_partition_parity hvc k (by omega) TC hTC_sub_V ha2 hTC_uniq
        -- Pick `(u, v)` as `(u₀, v₀)` or `(v₀, u₀)` so every `prev`-block in `R := {phi_l = v}` has EVEN `|T ∩ B|`!
        have hex_even_side : ∃ u v : Word m (steps[l]'(by omega)).h,
            u ≠ v ∧
            (∀ x ∈ V, ∀ y ∈ V, F x y →
              ((steps[l]'(by omega)).phi x = u ∧ (steps[l]'(by omega)).phi y = v) ∨
              ((steps[l]'(by omega)).phi x = v ∧ (steps[l]'(by omega)).phi y = u)) ∧
            (∀ y ∈ T, (steps[l]'(by omega)).phi y = v → Even (oldBlock y).card) := by
          by_cases hv_ev : ∀ y ∈ T, (steps[l]'(by omega)).phi y = v₀ → Even (oldBlock y).card
          · exact ⟨u₀, v₀, huv₀, hF_bip₀, hv_ev⟩
          · push Not at hv_ev
            obtain ⟨y₀, hy₀T, hy₀v, hy₀odd⟩ := hv_ev
            have hy₀_mem : y₀ ∈ oddVerts :=
              Finset.mem_filter.mpr ⟨hy₀T, Nat.not_even_iff_odd.mp hy₀odd⟩
            refine ⟨v₀, u₀, huv₀.symm, fun x hx y hy hFxy => (hF_bip₀ x hx y hy hFxy).symm, ?_⟩
            intro x hxT hxu
            by_contra hxnot
            have hx_mem : x ∈ oddVerts :=
              Finset.mem_filter.mpr ⟨hxT, Nat.not_even_iff_odd.mp hxnot⟩
            have hsb_xy : sameBlock prev x y₀ := hcase1 x hx_mem y₀ hy₀_mem
            have hsl : steps[l]'(by omega) ∈ prev := by
              simp only [prev]; rw [List.mem_iff_getElem]
              exact ⟨l, by simp [List.length_take]; omega, by simp⟩
            have hpeq := hsb_xy _ hsl
            exact huv₀ (hxu.symm.trans (hpeq.trans hy₀v))
        obtain ⟨u, v, huv, hF_bip, hR_even⟩ := hex_even_side
        let L : Word m H → Prop := fun x => (steps[l]'(by omega)).phi x = u
        let R : Word m H → Prop := fun x => (steps[l]'(by omega)).phi x = v
        -- Pick an element `c₀ ∈ TC` to fix the common prefix `pref_C` of level set `a`!
        obtain ⟨c₀, hc₀TC⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega) ha2)
        have hc₀T : c₀ ∈ T := (Finset.mem_filter.mp hc₀TC).1
        have hc₀V : c₀ ∈ V := hTV hc₀T
        have hc₀a : sk.phi c₀ = a := (Finset.mem_filter.mp hc₀TC).2
        let samePref (x : Word m H) : Prop := ∀ i : Fin m, i < sk.j → sk.z x i = sk.z c₀ i
        have hC_pref : ∀ x ∈ V, sk.phi x = a → samePref x := by
          intro x hxV hxa i hi
          exact hsk_valid.2 x hxV c₀ hc₀V (hxa.trans hc₀a.symm) i hi
        have hpref_prev : ∀ x ∈ V, ∀ y ∈ V, sameBlock prev x y → (samePref x ↔ samePref y) := by
          intro x hxV y hyV hsb
          constructor <;> intro hp i hi
          · exact (hsk_valid.1 x hxV y hyV hsb i hi).symm.trans (hp i hi)
          · exact (hsk_valid.1 x hxV y hyV hsb i hi).trans (hp i hi)
        -- Count edges of `F` from `T ∩ L ∩ C` to `T_R_pref := {y ∈ T | R y ∧ samePref y}`: EVEN!
        let TLC := T.filter fun x => L x ∧ sk.phi x = a
        let TRp := T.filter fun y => R y ∧ samePref y
        have htot_even : Even ((TLC ×ˢ TRp).filter (fun p => F p.1 p.2)).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := TLC)]
          · apply even_sum_of_forall_even
            intro x hx
            have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
            have hfib_eq : (((TLC ×ˢ TRp).filter fun p => F p.1 p.2).filter fun p => p.1 = x).card =
                (TRp.filter fun y => F x y).card := by
              refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
              · intro ⟨a', b'⟩ hp
                simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
                rcases hp with ⟨⟨⟨_, hb⟩, hFab⟩, rfl⟩
                exact ⟨hb, hFab⟩
              · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
                simp only [Finset.mem_filter] at h1 h2
                exact Prod.ext (h1.2.trans h2.2.symm) heq
              · intro y hy
                simp only [Finset.mem_filter] at hy
                exact ⟨(x, y), by simp [hx, hy.1, hy.2], rfl⟩
            rw [hfib_eq]
            -- `TRp.filter (F x ·)` is a union of `prev`-blocks `oldBlock y` (each with `Even` card!)
            let Sx := TRp.filter fun y => F x y
            have hSx_sub : Sx ⊆ T := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hSx_closed : ∀ y ∈ Sx, oldBlock y ⊆ Sx := by
              intro y hy z hz
              simp only [Sx, TRp, oldBlock, Finset.mem_filter] at hy hz ⊢
              have hsl : steps[l]'(by omega) ∈ prev := by
                simp only [prev]; rw [List.mem_iff_getElem]
                exact ⟨l, by simp [List.length_take]; omega, by simp⟩
              have hRz : R z := by simp only [R]; rw [← hz.2 _ hsl]; exact hy.1.2.1
              have hpz : samePref z := (hpref_prev y (hTV hy.1.1) z (hTV hz.1) hz.2).mp hy.1.2.2
              have hFxz : F x z :=
                (hF_const x (hTV hxT) x (hTV hxT) y (hTV hy.1.1) z (hTV hz.1)
                  (sameBlock_refl prev x) hz.2).mp hy.2
              exact ⟨⟨hz.1, hRz, hpz⟩, hFxz⟩
            -- Prove `Even Sx.card` by strong induction on `Sx` peeling off `oldBlock y`!
            have hpeel : ∀ (U : Finset (Word m H)), U ⊆ T →
                (∀ y ∈ U, oldBlock y ⊆ U ∧ Even (oldBlock y).card) → Even U.card := by
              intro U
              induction U using Finset.strongInduction with
              | H U ih =>
                intro hUT hUcl
                by_cases hemp : U = ∅
                · subst hemp; simp
                · obtain ⟨y, hyU⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
                  have ⟨hBsub, hBev⟩ := hUcl y hyU
                  have hyB : y ∈ oldBlock y :=
                    Finset.mem_filter.mpr ⟨hUT hyU, sameBlock_refl prev y⟩
                  have hss : U \ oldBlock y ⊂ U := by
                    rw [Finset.ssubset_iff_subset_ne]
                    refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
                    have : y ∈ U \ oldBlock y := by rw [heq]; exact hyU
                    exact (Finset.mem_sdiff.mp this).2 hyB
                  have hrest_ev : Even (U \ oldBlock y).card := by
                    apply ih (U \ oldBlock y) hss (Finset.Subset.trans Finset.sdiff_subset hUT)
                    intro z hz
                    rw [Finset.mem_sdiff] at hz
                    have ⟨hzBsub, hzBev⟩ := hUcl z hz.1
                    refine ⟨?_, hzBev⟩
                    intro w hw
                    refine Finset.mem_sdiff.mpr ⟨hzBsub hw, fun hwy => hz.2 ?_⟩
                    have h1 := (Finset.mem_filter.mp hw).2
                    have h2 := (Finset.mem_filter.mp hwy).2
                    exact Finset.mem_filter.mpr ⟨hUT hz.1, sameBlock_trans h2 (sameBlock_symm h1)⟩
                  have hcard_eq : U.card = (U \ oldBlock y).card + (oldBlock y).card := by
                    rw [Finset.card_sdiff_add_card_eq_card hBsub]
                  rw [hcard_eq]
                  exact hrest_ev.add hBev
            exact hpeel Sx hSx_sub (fun y hy => ⟨hSx_closed y hy,
              hR_even y ((Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)
                ((Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.1)⟩)
          · intro p hp
            exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        -- Group `(TLC ×ˢ TRp).filter F` by `b := sk.phi p.2` over `Bvals := insert a (TRp.image sk.phi)`!
        let Bvals : Finset (Word m sk.h) := insert a (TRp.image sk.phi)
        let fiberCount (b : Word m sk.h) : ℕ :=
          ((TLC ×ˢ (TRp.filter fun y => sk.phi y = b)).filter fun p => F p.1 p.2).card
        have hsum_Bvals : ((TLC ×ˢ TRp).filter fun p => F p.1 p.2).card =
            ∑ b ∈ Bvals, fiberCount b := by
          rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Word m H × Word m H => sk.phi p.2) (t := Bvals)]
          · apply Finset.sum_congr rfl
            intro b _
            congr 1
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, Finset.mem_product]
            tauto
          · intro p hp
            have hy : p.2 ∈ TRp := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem sk.phi hy)
        -- The `b = a` term equals `edgeCount TC F`, which is ODD!
        have hterm_a : fiberCount a = edgeCount TC F := by
          have hEC_TC : edgeCount TC F = (((TC.filter L) ×ˢ (TC.filter R)).filter fun p => F p.1 p.2).card :=
            edgeCount_bipartite hF_union.1 (fun x _ ⟨h1, h2⟩ => huv (h1.symm.trans h2))
              (fun x hx y hy hFxy => hF_bip x (hTC_sub_V hx) y (hTC_sub_V hy) hFxy)
          rw [hEC_TC]
          unfold fiberCount
          congr 1
          ext ⟨x, y⟩
          simp only [TLC, TRp, TC, Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro ⟨⟨⟨hxT, hxL, hxa⟩, ⟨⟨hyT, hyR, _⟩, hya⟩⟩, hFxy⟩
            exact ⟨⟨⟨⟨hxT, hxa⟩, hxL⟩, ⟨⟨hyT, hya⟩, hyR⟩⟩, hFxy⟩
          · rintro ⟨⟨⟨⟨hxT, hxa⟩, hxL⟩, ⟨⟨hyT, hya⟩, hyR⟩⟩, hFxy⟩
            exact ⟨⟨⟨hxT, hxL, hxa⟩, ⟨⟨hyT, hyR, hC_pref y (hTV hyT) hya⟩, hya⟩⟩, hFxy⟩
        rw [hsum_Bvals] at htot_even
        obtain ⟨b, hb_mem, hba, hb_odd⟩ := exists_other_odd_of_even_sum
          (Finset.mem_insert_self a _) htot_even (hterm_a.symm ▸ hF_odd_TC)
        -- Note `b ∈ TRp.image sk.phi`, so every `y ∈ V` with `sk.phi y = b` has `samePref y`!
        have hb_pref : ∀ y ∈ V, sk.phi y = b → samePref y := by
          have hb_img : b ∈ TRp.image sk.phi := by
            rcases Finset.mem_insert.mp hb_mem with rfl | himg
            · exact absurd rfl hba
            · exact himg
          obtain ⟨d₀, hd₀TRp, hd₀b⟩ := Finset.mem_image.mp hb_img
          have hd₀T : d₀ ∈ T := (Finset.mem_filter.mp hd₀TRp).1
          have hd₀p : samePref d₀ := (Finset.mem_filter.mp hd₀TRp).2.2
          intro y hyV hyb i hi
          exact (hsk_valid.2 y hyV d₀ (hTV hd₀T) (hyb.trans hd₀b.symm) i hi).trans (hd₀p i hi)
        -- Define `F'` = edges of `F` between `L ∩ C` and `R ∩ D`!
        let F' : Word m H → Word m H → Prop := fun x y =>
          F x y ∧ ((L x ∧ sk.phi x = a ∧ R y ∧ sk.phi y = b) ∨
                   (R x ∧ sk.phi x = b ∧ L y ∧ sk.phi y = a))
        have hF'_symm : ∀ x y, F' x y → F' y x := by
          intro x y ⟨h1, h2⟩
          refine ⟨hF_union.1 x y h1, ?_⟩
          rcases h2 with ⟨hL, ha', hR, hb'⟩ | ⟨hR, hb', hL, ha'⟩
          · exact Or.inr ⟨hR, hb', hL, ha'⟩
          · exact Or.inl ⟨hL, ha', hR, hb'⟩
        have hF'_union : IsUnionOfColorClasses V F' := by
          apply isUnionOfColorClasses_of_scol hF'_symm (fun x ⟨h, _⟩ => hF_union.2.1 x h)
          intro x hxV y hyV x' hx'V y' hy'V hsc ⟨hFxy, hside⟩
          -- First, `F x' y'` because `F` is a union of color classes!
          have hne_xy : x ≠ y := fun heq => hF_union.2.1 x (heq ▸ hFxy)
          have hne_xy' : x' ≠ y' := fun heq => by
            have hnone : scol m H x' y' = none := (scol_eq_none_iff x' y').mpr heq
            exact hne_xy ((scol_eq_none_iff x y).mp (hsc.trans hnone))
          have hcol_eq : colEdge x y hne_xy = colEdge x' y' hne_xy' := by
            rcases wordLT_trichotomy m H x y with h1 | h1 | h1
            · rw [scol_of_lt h1] at hsc
              rcases wordLT_trichotomy m H x' y' with h2 | h2 | h2
              · rw [scol_of_lt h2] at hsc
                rw [colEdge_of_lt h1, colEdge_of_lt h2]
                exact (Prod.mk.inj (Option.some.inj hsc)).2
              · exact absurd h2 hne_xy'
              · rw [scol_of_gt h2] at hsc; cases hsc
            · exact absurd h1 hne_xy
            · rw [scol_of_gt h1] at hsc
              rcases wordLT_trichotomy m H x' y' with h2 | h2 | h2
              · rw [scol_of_lt h2] at hsc; cases hsc
              · exact absurd h2 hne_xy'
              · rw [scol_of_gt h2] at hsc
                rw [colEdge_symm hne_xy, colEdge_of_lt h1, colEdge_symm hne_xy', colEdge_of_lt h2]
                exact (Prod.mk.inj (Option.some.inj hsc)).2
          have hFxy' : F x' y' := hF_union.2.2 x hxV y hyV x' hx'V y' hy'V hne_xy hne_xy' hcol_eq hFxy
          -- Second, the sign at `steps[l]` forces `(phi_l x', phi_l y') = (phi_l x, phi_l y)`!
          have hsc_l : scol m (steps[l]'(by omega)).h ((steps[l]'(by omega)).phi x')
              ((steps[l]'(by omega)).phi y') =
              scol m (steps[l]'(by omega)).h ((steps[l]'(by omega)).phi x)
              ((steps[l]'(by omega)).phi y) := by
            simpa only [RefineStep.phi, RefineStep.z, applyPath] using
              (scol_applyPath ((steps[l]'(by omega)).π.snoc (steps[l]'(by omega)).j) hsc).symm
          -- Third, `sk.z x` and `sk.z y` have the SAME prefix `< sk.j` and differ at `sk.j` (`a ≠ b`),
          -- so `scol_firstDiff_recover` forces `sk.phi x' = sk.phi x` and `sk.phi y' = sk.phi y`!
          have hsc_z : scol m (sk.h + 1) (sk.z x) (sk.z y) = scol m (sk.h + 1) (sk.z x') (sk.z y') :=
            scol_applyPath sk.π hsc
          refine ⟨hFxy', ?_⟩
          rcases hside with ⟨hxL, hxa, hyR, hyb⟩ | ⟨hxR, hxb, hyL, hya⟩
          · have hpref_xy : ∀ i : Fin m, i < sk.j → sk.z x i = sk.z y i := fun i hi =>
              (hC_pref x hxV hxa i hi).trans (hb_pref y hyV hyb i hi).symm
            have hne_j : sk.z x sk.j ≠ sk.z y sk.j := by
              change sk.phi x ≠ sk.phi y; rw [hxa, hyb]; exact hba.symm
            have ⟨hpkx, hpky⟩ := scol_firstDiff_recover hpref_xy hne_j hsc_z
            have hset_l : ((steps[l]'(by omega)).phi x' = (steps[l]'(by omega)).phi x ∧
                (steps[l]'(by omega)).phi y' = (steps[l]'(by omega)).phi y) ∨
                ((steps[l]'(by omega)).phi x' = (steps[l]'(by omega)).phi y ∧
                (steps[l]'(by omega)).phi y' = (steps[l]'(by omega)).phi x) := by
              rw [hxL, hyR]
              exact hF_bip x' hx'V y' hy'V hFxy'
            have hne_l : (steps[l]'(by omega)).phi x ≠ (steps[l]'(by omega)).phi y := by
              rw [hxL, hyR]; exact huv
            have ⟨hlx, hly⟩ := scol_same_pair hne_l hset_l hsc_l
            exact Or.inl ⟨hlx.trans hxL, hpkx.trans hxa, hly.trans hyR, hpky.trans hyb⟩
          · have hpref_xy : ∀ i : Fin m, i < sk.j → sk.z x i = sk.z y i := fun i hi =>
              (hb_pref x hxV hxb i hi).trans (hC_pref y hyV hya i hi).symm
            have hne_j : sk.z x sk.j ≠ sk.z y sk.j := by
              change sk.phi x ≠ sk.phi y; rw [hxb, hya]; exact hba
            have ⟨hpkx, hpky⟩ := scol_firstDiff_recover hpref_xy hne_j hsc_z
            have hset_l : ((steps[l]'(by omega)).phi x' = (steps[l]'(by omega)).phi x ∧
                (steps[l]'(by omega)).phi y' = (steps[l]'(by omega)).phi y) ∨
                ((steps[l]'(by omega)).phi x' = (steps[l]'(by omega)).phi y ∧
                (steps[l]'(by omega)).phi y' = (steps[l]'(by omega)).phi x) := by
              rw [hxR, hyL]
              exact (hF_bip x' hx'V y' hy'V hFxy').symm
            have hne_l : (steps[l]'(by omega)).phi x ≠ (steps[l]'(by omega)).phi y := by
              rw [hxR, hyL]; exact huv.symm
            have ⟨hlx, hly⟩ := scol_same_pair hne_l hset_l hsc_l
            exact Or.inr ⟨hlx.trans hxR, hpkx.trans hxb, hly.trans hyL, hpky.trans hya⟩
        -- Edge count of `F'` on `T` equals `fiberCount b` (ODD!)
        have hEC_F' : edgeCount T F' = fiberCount b := by
          have h1 := edgeCount_bipartite (T := T) hF'_symm
            (L := fun x => L x ∧ sk.phi x = a) (R := fun y => R y ∧ sk.phi y = b)
            (fun _ _ ⟨⟨_, ha'⟩, ⟨_, hb'⟩⟩ => hba (hb'.symm.trans ha'))
            (fun _ _ _ _ ⟨_, h⟩ => by
              rcases h with ⟨hL, ha', hR, hb'⟩ | ⟨hR, hb', hL, ha'⟩
              · exact Or.inl ⟨⟨hL, ha'⟩, ⟨hR, hb'⟩⟩
              · exact Or.inr ⟨⟨hR, hb'⟩, ⟨hL, ha'⟩⟩)
          rw [h1]
          unfold fiberCount
          congr 1
          ext ⟨x, y⟩
          simp only [F', TLC, TRp, Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro ⟨⟨⟨hxT, hxL, hxa⟩, ⟨hyT, hyR, hyb⟩⟩, hFxy, _⟩
            exact ⟨⟨⟨hxT, hxL, hxa⟩, ⟨⟨hyT, hyR, hb_pref y (hTV hyT) hyb⟩, hyb⟩⟩, hFxy⟩
          · rintro ⟨⟨⟨hxT, hxL, hxa⟩, ⟨⟨hyT, hyR, _⟩, hyb⟩⟩, hFxy⟩
            exact ⟨⟨⟨hxT, hxL, hxa⟩, ⟨hyT, hyR, hyb⟩⟩, hFxy, Or.inl ⟨hxL, hxa, hyR, hyb⟩⟩
        refine ⟨F', hF'_union, hEC_F'.symm ▸ hb_odd, ?_, k, by omega, a, b, hba.symm, ?_⟩
        · intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ h1 h2
          have ⟨h1p, h1k⟩ := (hsame_curr x₁ x₂).mp h1
          have ⟨h2p, h2k⟩ := (hsame_curr y₁ y₂).mp h2
          have hsl : steps[l]'(by omega) ∈ prev := by
            simp only [prev]; rw [List.mem_iff_getElem]
            exact ⟨l, by simp [List.length_take]; omega, by simp⟩
          have hL12 : L x₁ ↔ L x₂ := by simp only [L, h1p _ hsl]
          have hR12 : R x₁ ↔ R x₂ := by simp only [R, h1p _ hsl]
          have hLy12 : L y₁ ↔ L y₂ := by simp only [L, h2p _ hsl]
          have hRy12 : R y₁ ↔ R y₂ := by simp only [R, h2p _ hsl]
          have hF12 := hF_const x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ h1p h2p
          simp only [F', hF12, hL12, hR12, hLy12, hRy12, h1k, h2k]
        · intro x _ y _ ⟨_, h⟩
          rcases h with ⟨_, hxa, _, hyb⟩ | ⟨_, hxb, _, hya⟩
          · exact Or.inl ⟨hxa, hyb⟩
          · exact Or.inr ⟨hxb, hya⟩
      · -- Case 2: Each level set of `sk.phi` meets `T` at most once!
        push Not at hcase3
        -- Some `prev`-block contains ≥ 2 vertices of `T`!
        have hex_pair : ∃ x₀ ∈ T, ∃ y₀ ∈ T, x₀ ≠ y₀ ∧ sameBlock prev x₀ y₀ := by
          by_contra hnone
          push Not at hnone
          -- Every `x ∈ T` has `oldBlock x = {x}` (size 1, odd!), so every `x ∈ T` is in `oddVerts`,
          -- contradicting `hcase1` since `|T| ≥ 2`!
          obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
          have hB1 : ∀ z ∈ T, oldBlock z = {z} := by
            intro z hz
            ext w
            simp only [oldBlock, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hwT, hsb⟩
              by_contra hne_wz
              exact hnone z hz w hwT (Ne.symm hne_wz) hsb
            · rintro rfl; exact ⟨hz, sameBlock_refl prev w⟩
          have hx_odd : x ∈ oddVerts := Finset.mem_filter.mpr ⟨hx, by rw [hB1 x hx]; simp⟩
          have hy_odd : y ∈ oddVerts := Finset.mem_filter.mpr ⟨hy, by rw [hB1 y hy]; simp⟩
          exact hnone x hx y hy hne (hcase1 x hx_odd y hy_odd)
        obtain ⟨x₀, hx₀T, y₀, hy₀T, hne₀, hsb₀⟩ := hex_pair
        let a := sk.phi x₀
        let b := sk.phi y₀
        have hab : a ≠ b := fun heq => hne₀ (huniq x₀ hx₀T y₀ hy₀T ((hsame_curr x₀ y₀).mpr ⟨hsb₀, heq⟩))
        -- `C = {sk.phi = a}` and `D = {sk.phi = b}` have the same prefix `< sk.j` (since `sameBlock prev x₀ y₀`)!
        have hCD_pref : ∀ x ∈ V, ∀ y ∈ V, sk.phi x = a → sk.phi y = b →
            ∀ i : Fin m, i < sk.j → sk.z x i = sk.z y i := by
          intro x hxV y hyV hxa hyb i hi
          have h1 := hsk_valid.2 x hxV x₀ (hTV hx₀T) hxa i hi
          have h2 := hsk_valid.1 x₀ (hTV hx₀T) y₀ (hTV hy₀T) hsb₀ i hi
          have h3 := hsk_valid.2 y₀ (hTV hy₀T) y hyV hyb.symm i hi
          exact h1.trans (h2.trans h3)
        -- Define `F` = edges between `C` and `D` whose endpoints are in the same `prev`-block!
        let F : Word m H → Word m H → Prop := fun x y =>
          sameBlock prev x y ∧ ((sk.phi x = a ∧ sk.phi y = b) ∨ (sk.phi x = b ∧ sk.phi y = a))
        have hF_symm : ∀ x y, F x y → F y x := by
          intro x y ⟨hsb, h⟩
          exact ⟨sameBlock_symm hsb, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
        have hF_union : IsUnionOfColorClasses V F := by
          apply isUnionOfColorClasses_of_scol hF_symm
            (fun x ⟨_, h⟩ => h.elim (fun ⟨h1, h2⟩ => hab (h1.symm.trans h2))
              (fun ⟨h1, h2⟩ => hab (h2.symm.trans h1)))
          intro x hxV y hyV x' _ y' _ hsc ⟨hsb, hside⟩
          have hsb' : sameBlock prev x' y' := (sameBlock_of_scol_eq prev hsc).mp hsb
          have hsc_z : scol m (sk.h + 1) (sk.z x) (sk.z y) = scol m (sk.h + 1) (sk.z x') (sk.z y') :=
            scol_applyPath sk.π hsc
          refine ⟨hsb', ?_⟩
          rcases hside with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
          · have ⟨h1, h2⟩ := scol_firstDiff_recover (hCD_pref x hxV y hyV hxa hyb)
              (by change sk.phi x ≠ sk.phi y; rw [hxa, hyb]; exact hab) hsc_z
            exact Or.inl ⟨h1.trans hxa, h2.trans hyb⟩
          · have ⟨h1, h2⟩ := scol_firstDiff_recover
              (fun i hi => (hCD_pref y hyV x hxV hya hxb i hi).symm)
              (by change sk.phi x ≠ sk.phi y; rw [hxb, hya]; exact hab.symm) hsc_z
            exact Or.inr ⟨h1.trans hxb, h2.trans hya⟩
        -- Exactly ONE edge of `F` lies on `T`: `{x₀, y₀}`!
        have hEC_one : edgeCount T F = 1 := by
          rw [edgeCount_bipartite hF_symm (L := fun x => sk.phi x = a) (R := fun y => sk.phi y = b)
            (fun _ _ ⟨h1, h2⟩ => hab (h1.symm.trans h2)) (fun _ _ _ _ h => h.2)]
          have hTa : T.filter (fun x => sk.phi x = a) = {x₀} := by
            have hle1 : (T.filter fun x => sk.phi x = a).card ≤ 1 := by
              have := hcase3 a; omega
            have hmem : x₀ ∈ T.filter (fun x => sk.phi x = a) := Finset.mem_filter.mpr ⟨hx₀T, rfl⟩
            ext z
            simp only [Finset.mem_singleton]
            constructor
            · intro hz; exact Finset.card_le_one.mp hle1 z hz x₀ hmem
            · rintro rfl; exact hmem
          have hTb : T.filter (fun y => sk.phi y = b) = {y₀} := by
            have hle1 : (T.filter fun y => sk.phi y = b).card ≤ 1 := by
              have := hcase3 b; omega
            have hmem : y₀ ∈ T.filter (fun y => sk.phi y = b) := Finset.mem_filter.mpr ⟨hy₀T, rfl⟩
            ext z
            simp only [Finset.mem_singleton]
            constructor
            · intro hz; exact Finset.card_le_one.mp hle1 z hz y₀ hmem
            · rintro rfl; exact hmem
          rw [hTa, hTb]
          convert Finset.card_singleton (x₀, y₀)
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hsb₀, Or.inl ⟨rfl, rfl⟩⟩
        refine ⟨F, hF_union, by rw [hEC_one]; exact odd_one, ?_, k, by omega, a, b, hab, fun _ _ _ _ h => h.2⟩
        intro x₁ _ x₂ _ y₁ _ y₂ _ h1 h2
        have ⟨h1p, h1k⟩ := (hsame_curr x₁ x₂).mp h1
        have ⟨h2p, h2k⟩ := (hsame_curr y₁ y₂).mp h2
        have hsb_iff : sameBlock prev x₁ y₁ ↔ sameBlock prev x₂ y₂ :=
          ⟨fun h => sameBlock_trans (sameBlock_symm h1p) (sameBlock_trans h h2p),
           fun h => sameBlock_trans h1p (sameBlock_trans h (sameBlock_symm h2p))⟩
        simp only [F, hsb_iff, h1k, h2k]

/-! ### Theorem 2.1 (`prop:exclusion`): `c_{p-1}` is `K_p`-odd -/

/-- **Theorem 2.1 (`arXiv:2612.11800`)**: For every `p ≥ 2` (in particular every `p ≥ 4`) and
`m ≥ 2`, the coloring `c_{p-1}` on `A_{p-1}` is `K_p`-odd: every `p`-subset `V ⊆ A_{p-1}` has
some color occurring on an odd number of its edges. -/
theorem prop_exclusion_proof {p m : ℕ} (hp : 2 ≤ p)
    (V : Finset (Word m (p - 1))) (hV : V.card = p) :
    ∃ c : Color m (p - 1),
      Odd ((V ×ˢ V).filter fun e => ∃ hlt : wordLT m (p - 1) e.1 e.2,
        colOrd m (p - 1) e.1 e.2 hlt = c).card := by
  by_contra hall_even
  push Not at hall_even
  have hVle : V.card ≤ (p - 1) + 1 := by omega
  obtain ⟨steps, hvc, hdisc⟩ := build_valid_chain V hVle
  obtain ⟨F, hF_union, hF_odd, _⟩ :=
    claim_partition_parity hvc steps.length (le_refl _) V (Finset.Subset.refl V) (by omega)
      (by simpa [List.take_length] using hdisc)
  -- Partition the ordered edges of `F` on `V` by their color `colOrd`: each nonempty fiber is a
  -- FULL color class on `V`, hence has EVEN size!
  let E_F := (V ×ˢ V).filter fun e => wordLT m (p - 1) e.1 e.2 ∧ F e.1 e.2
  have hcard_EF : E_F.card = edgeCount V F := rfl
  let colorOf (e : Word m (p - 1) × Word m (p - 1)) : Option (Color m (p - 1)) :=
    if hlt : wordLT m (p - 1) e.1 e.2 then some (colOrd m (p - 1) e.1 e.2 hlt) else none
  let C_F := E_F.image colorOf
  have hsum : E_F.card = ∑ oc ∈ C_F, (E_F.filter fun e => colorOf e = oc).card :=
    Finset.card_eq_sum_card_fiberwise (fun e he => Finset.mem_image_of_mem colorOf he)
  have hev_EF : Even E_F.card := by
    rw [hsum]
    apply even_sum_of_forall_even
    intro oc hoc
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hoc
    have he₀' := Finset.mem_filter.mp he₀
    have hlt₀ : wordLT m (p - 1) e₀.1 e₀.2 := he₀'.2.1
    have hF₀ : F e₀.1 e₀.2 := he₀'.2.2
    have hmem₀ := Finset.mem_product.mp he₀'.1
    let c₀ := colOrd m (p - 1) e₀.1 e₀.2 hlt₀
    have hfib : E_F.filter (fun e => colorOf e = colorOf e₀) =
        (V ×ˢ V).filter (fun e => ∃ hlt : wordLT m (p - 1) e.1 e.2,
          colOrd m (p - 1) e.1 e.2 hlt = c₀) := by
      ext ⟨x, y⟩
      simp only [E_F, colorOf, hlt₀, ↓reduceDIte, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hxV, hyV⟩, hlt, _⟩, heq⟩
        simp only [hlt, ↓reduceDIte, Option.some.injEq] at heq
        exact ⟨⟨hxV, hyV⟩, hlt, heq⟩
      · rintro ⟨⟨hxV, hyV⟩, hlt, hceq⟩
        have hne₀ : e₀.1 ≠ e₀.2 := fun h => wordLT_irrefl m (p - 1) e₀.1 (h ▸ hlt₀)
        have hne : x ≠ y := fun h => wordLT_irrefl m (p - 1) x (h ▸ hlt)
        have hcol_eq : colEdge e₀.1 e₀.2 hne₀ = colEdge x y hne := by
          rw [colEdge_of_lt hlt₀, colEdge_of_lt hlt, hceq]
        have hFxy : F x y := hF_union.2.2 e₀.1 hmem₀.1 e₀.2 hmem₀.2 x hxV y hyV hne₀ hne hcol_eq hF₀
        refine ⟨⟨⟨hxV, hyV⟩, hlt, hFxy⟩, ?_⟩
        simp only [hlt, ↓reduceDIte, hceq]; rfl
    rw [hfib]
    exact Nat.not_odd_iff_even.mp (hall_even c₀)
  rw [hcard_EF] at hev_EF
  exact (Nat.not_odd_iff_even.mpr hev_EF) hF_odd

end OddRamseyCliques
