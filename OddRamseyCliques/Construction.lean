module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

public section

namespace OddRamseyCliques

open scoped Classical

/-! ### Recursive word sets `A_h` with lexicographic linear order -/

/-- The recursive vertex set `A_h` from Section 2 of `arXiv:2612.11800`:
`A_0 = Fin (2 ^ m)` and `A_{h+1} = Fin m → A_h`. -/
@[expose] def Word (m : ℕ) : ℕ → Type
  | 0 => Fin (2 ^ m)
  | h + 1 => Fin m → Word m h

noncomputable instance wordFintype (m : ℕ) : ∀ h : ℕ, Fintype (Word m h)
  | 0 => inferInstanceAs (Fintype (Fin (2 ^ m)))
  | h + 1 =>
    letI := wordFintype m h
    inferInstanceAs (Fintype (Fin m → Word m h))

theorem card_word (m : ℕ) : ∀ h : ℕ, Fintype.card (Word m h) = 2 ^ (m ^ (h + 1))
  | 0 => by
    change Fintype.card (Fin (2 ^ m)) = 2 ^ (m ^ 1)
    simp
  | h + 1 => by
    have ih := card_word m h
    change Fintype.card (Fin m → Word m h) = 2 ^ (m ^ (h + 2))
    rw [Fintype.card_fun, Fintype.card_fin, ih, ← pow_mul, ← pow_succ]

/-- Strict lexicographic order on `Word m h`. -/
@[expose] def wordLT (m : ℕ) : ∀ h : ℕ, Word m h → Word m h → Prop
  | 0, x, y => x.val < y.val
  | h + 1, x, y => ∃ i : Fin m, (∀ j : Fin m, j < i → x j = y j) ∧ wordLT m h (x i) (y i)

theorem wordLT_irrefl (m : ℕ) : ∀ (h : ℕ) (x : Word m h), ¬ wordLT m h x x
  | 0, x => Nat.lt_irrefl x.val
  | h + 1, x => by
    rintro ⟨i, _, hi⟩
    exact wordLT_irrefl m h (x i) hi

theorem wordLT_trans (m : ℕ) : ∀ (h : ℕ) {x y z : Word m h},
    wordLT m h x y → wordLT m h y z → wordLT m h x z
  | 0, _, _, _, h1, h2 => Nat.lt_trans h1 h2
  | h + 1, x, y, z, ⟨i₁, hp₁, hl₁⟩, ⟨i₂, hp₂, hl₂⟩ => by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · refine ⟨i₁, fun j hj => (hp₁ j hj).trans (hp₂ j (lt_trans hj hlt)), ?_⟩
      rw [← hp₂ i₁ hlt]; exact hl₁
    · exact ⟨i₁, fun j hj => (hp₁ j hj).trans (hp₂ j hj), wordLT_trans m h hl₁ hl₂⟩
    · refine ⟨i₂, fun j hj => (hp₁ j (lt_trans hj hgt)).trans (hp₂ j hj), ?_⟩
      rw [hp₁ i₂ hgt]; exact hl₂

theorem wordLT_asymm (m : ℕ) (h : ℕ) {x y : Word m h}
    (h1 : wordLT m h x y) (h2 : wordLT m h y x) : False :=
  wordLT_irrefl m h x (wordLT_trans m h h1 h2)

theorem diffCoords_nonempty {m h : ℕ} (x y : Word m (h + 1)) (hne : x ≠ y) :
    (Finset.univ.filter fun i : Fin m => x i ≠ y i).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hne
  funext i
  by_contra hne_i
  have hmem : i ∈ Finset.univ.filter (fun j : Fin m => x j ≠ y j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty i hmem

/-- First differing coordinate of two distinct elements of `Word m (h + 1)`. -/
@[expose] noncomputable def firstDiff {m h : ℕ} (x y : Word m (h + 1)) (hne : x ≠ y) : Fin m :=
  Finset.min' (Finset.univ.filter fun i : Fin m => x i ≠ y i) (diffCoords_nonempty x y hne)

theorem firstDiff_ne {m h : ℕ} (x y : Word m (h + 1)) (hne : x ≠ y) :
    x (firstDiff x y hne) ≠ y (firstDiff x y hne) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (diffCoords_nonempty x y hne))).2

theorem firstDiff_prefix {m h : ℕ} (x y : Word m (h + 1)) (hne : x ≠ y)
    (j : Fin m) (hj : j < firstDiff x y hne) : x j = y j := by
  by_contra hne_j
  have hmem : j ∈ Finset.univ.filter (fun i : Fin m => x i ≠ y i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
  have hle : firstDiff x y hne ≤ j := Finset.min'_le _ j hmem
  exact not_lt_of_ge hle hj

theorem firstDiff_unique {m h : ℕ} {x y : Word m (h + 1)} (hne : x ≠ y)
    {i : Fin m} (hpref : ∀ j : Fin m, j < i → x j = y j) (hi : x i ≠ y i) :
    firstDiff x y hne = i := by
  apply le_antisymm
  · exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  · by_contra hlt
    rw [not_le] at hlt
    exact firstDiff_ne x y hne (hpref _ hlt)

theorem wordLT_trichotomy (m : ℕ) : ∀ (h : ℕ) (x y : Word m h),
    wordLT m h x y ∨ x = y ∨ wordLT m h y x
  | 0, x, y => by
    rcases lt_trichotomy x.val y.val with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (Fin.ext h2))
    · exact Or.inr (Or.inr h3)
  | h + 1, x, y => by
    by_cases hxy : x = y
    · exact Or.inr (Or.inl hxy)
    · let i := firstDiff x y hxy
      have hne := firstDiff_ne x y hxy
      have hpref := firstDiff_prefix x y hxy
      rcases wordLT_trichotomy m h (x i) (y i) with hlt | heq | hgt
      · exact Or.inl ⟨i, hpref, hlt⟩
      · exact absurd heq hne
      · exact Or.inr (Or.inr ⟨i, fun j hj => (hpref j hj).symm, hgt⟩)

theorem wordLT_firstDiff_iff {m h : ℕ} {x y : Word m (h + 1)} (hne : x ≠ y) :
    wordLT m (h + 1) x y ↔ wordLT m h (x (firstDiff x y hne)) (y (firstDiff x y hne)) := by
  constructor
  · rintro ⟨i, hp, hl⟩
    have hi : firstDiff x y hne = i :=
      firstDiff_unique hne hp (fun heq => wordLT_irrefl m h (x i) (heq ▸ hl))
    rwa [hi]
  · intro hl
    exact ⟨firstDiff x y hne, firstDiff_prefix x y hne, hl⟩

/-! ### Recursive edge coloring `c_h` and signed coloring `ĉ_h` -/

/-- Color alphabet `Color m h` for `c_h` from Eq. (1)/(2) of `arXiv:2612.11800`. -/
@[expose] def Color (m : ℕ) : ℕ → Type
  | 0 => Unit
  | h + 1 => Fin m × Word m h × Word m h × (Fin m → Option (Bool × Color m h))

/-- Signed color alphabet `SignedColor m h` (`none` = `★`, `some (true, c)` = `(+, c)`,
`some (false, c)` = `(-, c)`). -/
abbrev SignedColor (m h : ℕ) : Type := Option (Bool × Color m h)

noncomputable instance colorFintype (m : ℕ) : ∀ h : ℕ, Fintype (Color m h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h + 1 =>
    letI := colorFintype m h
    inferInstanceAs (Fintype (Fin m × Word m h × Word m h × (Fin m → Option (Bool × Color m h))))

/-- Flip the sign of a signed color (`★ ↦ ★`, `(+, c) ↦ (-, c)`, `(-, c) ↦ (+, c)`). -/
@[expose] def flipSigned {m h : ℕ} : SignedColor m h → SignedColor m h
  | none => none
  | some (b, c) => some (!b, c)

theorem flipSigned_invol {m h : ℕ} (s : SignedColor m h) : flipSigned (flipSigned s) = s := by
  cases s with
  | none => rfl
  | some p => cases p with | mk b c => cases b <;> rfl

/-- Ordered edge coloring `colOrd m h x y` defined for `wordLT m h x y`. -/
@[expose] noncomputable def colOrd (m : ℕ) :
    ∀ h : ℕ, (x y : Word m h) → wordLT m h x y → Color m h
  | 0, _, _, _ => ()
  | h + 1, x, y, hlt =>
    have hne : x ≠ y := fun heq => wordLT_irrefl m (h + 1) x (heq ▸ hlt)
    let i := firstDiff x y hne
    (i, x i, y i, fun j =>
      if h1 : wordLT m h (x j) (y j) then some (true, colOrd m h (x j) (y j) h1)
      else if h2 : wordLT m h (y j) (x j) then some (false, colOrd m h (y j) (x j) h2)
      else none)

/-- Signed edge color `ĉ_h(x, y)` for arbitrary ordered pairs `(x, y) ∈ A_h × A_h`. -/
@[expose] noncomputable def scol (m h : ℕ) (x y : Word m h) : SignedColor m h :=
  if h1 : wordLT m h x y then some (true, colOrd m h x y h1)
  else if h2 : wordLT m h y x then some (false, colOrd m h y x h2)
  else none

/-- Unordered symmetric edge coloring `c_h(x, y)` for distinct `x, y ∈ A_h`. -/
@[expose] noncomputable def colEdge {m h : ℕ} (x y : Word m h) (hne : x ≠ y) : Color m h :=
  if h1 : wordLT m h x y then colOrd m h x y h1
  else colOrd m h y x (by
    rcases wordLT_trichotomy m h x y with hlt | heq | hgt
    · exact absurd hlt h1
    · exact absurd heq hne
    · exact hgt)

theorem colEdge_symm {m h : ℕ} {x y : Word m h} (hne : x ≠ y) :
    colEdge x y hne = colEdge y x hne.symm := by
  unfold colEdge
  by_cases h1 : wordLT m h x y
  · have h2 : ¬ wordLT m h y x := fun hgt => wordLT_asymm m h h1 hgt
    simp only [h1, h2, ↓reduceDIte]
  · have h2 : wordLT m h y x := by
      rcases wordLT_trichotomy m h x y with hlt | heq | hgt
      · exact absurd hlt h1
      · exact absurd heq hne
      · exact hgt
    simp only [h1, h2, ↓reduceDIte]

theorem colEdge_of_lt {m h : ℕ} {x y : Word m h} (hlt : wordLT m h x y) :
    colEdge x y (fun heq => wordLT_irrefl m h x (heq ▸ hlt)) = colOrd m h x y hlt := by
  unfold colEdge
  simp only [hlt, ↓reduceDIte]

theorem scol_eq_none_iff {m h : ℕ} (x y : Word m h) :
    scol m h x y = none ↔ x = y := by
  unfold scol
  by_cases h1 : wordLT m h x y
  · simp only [h1, ↓reduceDIte, reduceCtorEq, false_iff]
    exact fun heq => wordLT_irrefl m h x (heq ▸ h1)
  · by_cases h2 : wordLT m h y x
    · simp only [h1, h2, ↓reduceDIte, reduceCtorEq, false_iff]
      exact fun heq => wordLT_irrefl m h x (heq ▸ h2)
    · simp only [h1, h2, ↓reduceDIte, true_iff]
      rcases wordLT_trichotomy m h x y with hlt | heq | hgt
      · exact absurd hlt h1
      · exact heq
      · exact absurd hgt h2

theorem scol_of_lt {m h : ℕ} {x y : Word m h} (hlt : wordLT m h x y) :
    scol m h x y = some (true, colOrd m h x y hlt) := by
  unfold scol
  simp only [hlt, ↓reduceDIte]

theorem scol_of_gt {m h : ℕ} {x y : Word m h} (hgt : wordLT m h y x) :
    scol m h x y = some (false, colOrd m h y x hgt) := by
  have h1 : ¬ wordLT m h x y := fun hlt => wordLT_asymm m h hlt hgt
  unfold scol
  simp only [h1, hgt, ↓reduceDIte]

theorem scol_flip {m h : ℕ} (x y : Word m h) :
    scol m h y x = flipSigned (scol m h x y) := by
  rcases wordLT_trichotomy m h x y with hlt | rfl | hgt
  · rw [scol_of_lt hlt, scol_of_gt hlt]; rfl
  · rw [(scol_eq_none_iff x x).mpr rfl]; rfl
  · rw [scol_of_gt hgt, scol_of_lt hgt]; rfl

theorem scol_same_pair {m h : ℕ} {x y x' y' : Word m h}
    (hne : x ≠ y)
    (hset : (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x))
    (heq : scol m h x' y' = scol m h x y) :
    x' = x ∧ y' = y := by
  rcases hset with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exfalso
    rw [h1, h2] at heq
    rcases wordLT_trichotomy m h x y with hlt | hxy | hgt
    · rw [scol_of_gt hlt, scol_of_lt hlt] at heq; cases heq
    · exact hne hxy
    · rw [scol_of_lt hgt, scol_of_gt hgt] at heq; cases heq

/-- Equation (3) of `arXiv:2612.11800`: equal signed colors at level `h + 1` force equal signed
colors in every coordinate `j ∈ Fin m` at level `h`. -/
theorem scol_coord {m h : ℕ} {x y x' y' : Word m (h + 1)}
    (heq : scol m (h + 1) x y = scol m (h + 1) x' y') (j : Fin m) :
    scol m h (x j) (y j) = scol m h (x' j) (y' j) := by
  rcases wordLT_trichotomy m (h + 1) x y with hlt | rfl | hgt
  · rw [scol_of_lt hlt] at heq
    rcases wordLT_trichotomy m (h + 1) x' y' with hlt' | rfl | hgt'
    · rw [scol_of_lt hlt'] at heq
      have hcol : colOrd m (h + 1) x y hlt = colOrd m (h + 1) x' y' hlt' :=
        (Prod.mk.inj (Option.some.inj heq)).2
      exact congrArg (fun c : Color m (h + 1) => c.2.2.2 j) hcol
    · rw [(scol_eq_none_iff x' x').mpr rfl] at heq; cases heq
    · rw [scol_of_gt hgt'] at heq; cases heq
  · rw [(scol_eq_none_iff x x).mpr rfl] at heq
    have hxy' : x' = y' := (scol_eq_none_iff x' y').mp heq.symm
    subst hxy'
    rw [(scol_eq_none_iff (x j) (x j)).mpr rfl, (scol_eq_none_iff (x' j) (x' j)).mpr rfl]
  · rw [scol_of_gt hgt] at heq
    rcases wordLT_trichotomy m (h + 1) x' y' with hlt' | rfl | hgt'
    · rw [scol_of_lt hlt'] at heq; cases heq
    · rw [(scol_eq_none_iff x' x').mpr rfl] at heq; cases heq
    · rw [scol_of_gt hgt'] at heq
      have hcol : colOrd m (h + 1) y x hgt = colOrd m (h + 1) y' x' hgt' :=
        (Prod.mk.inj (Option.some.inj heq)).2
      have h4 : scol m h (y j) (x j) = scol m h (y' j) (x' j) :=
        congrArg (fun c : Color m (h + 1) => c.2.2.2 j) hcol
      rw [scol_flip (x j) (y j), scol_flip (x' j) (y' j)] at h4
      have h5 := congrArg flipSigned h4
      rwa [flipSigned_invol, flipSigned_invol] at h5

/-- First-difference recovery: if `x` and `y` first differ at coordinate `i`, then any pair
`(x', y')` with the same signed color satisfies `x' i = x i` and `y' i = y i`. -/
theorem scol_firstDiff_recover {m h : ℕ} {x y x' y' : Word m (h + 1)}
    {i : Fin m} (hpref : ∀ j : Fin m, j < i → x j = y j) (hne_i : x i ≠ y i)
    (heq : scol m (h + 1) x y = scol m (h + 1) x' y') :
    x' i = x i ∧ y' i = y i := by
  have hne : x ≠ y := fun h0 => hne_i (congrFun h0 i)
  have hfd : firstDiff x y hne = i := firstDiff_unique hne hpref hne_i
  rcases wordLT_trichotomy m (h + 1) x y with hlt | hxy | hgt
  · rw [scol_of_lt hlt] at heq
    rcases wordLT_trichotomy m (h + 1) x' y' with hlt' | rfl | hgt'
    · rw [scol_of_lt hlt'] at heq
      have hcol : colOrd m (h + 1) x y hlt = colOrd m (h + 1) x' y' hlt' :=
        (Prod.mk.inj (Option.some.inj heq)).2
      have hne' : x' ≠ y' := fun h0 => wordLT_irrefl m (h + 1) x' (h0 ▸ hlt')
      have h1 : firstDiff x y hne = firstDiff x' y' hne' :=
        congrArg (fun c : Color m (h + 1) => c.1) hcol
      have h2 : x (firstDiff x y hne) = x' (firstDiff x' y' hne') :=
        congrArg (fun c : Color m (h + 1) => c.2.1) hcol
      have h3 : y (firstDiff x y hne) = y' (firstDiff x' y' hne') :=
        congrArg (fun c : Color m (h + 1) => c.2.2.1) hcol
      rw [hfd] at h1 h2 h3
      rw [← h1] at h2 h3
      exact ⟨h2.symm, h3.symm⟩
    · rw [(scol_eq_none_iff x' x').mpr rfl] at heq; cases heq
    · rw [scol_of_gt hgt'] at heq; cases heq
  · exact absurd hxy hne
  · rw [scol_of_gt hgt] at heq
    have hfd_rev : firstDiff y x hne.symm = i :=
      firstDiff_unique hne.symm (fun j hj => (hpref j hj).symm) hne_i.symm
    rcases wordLT_trichotomy m (h + 1) x' y' with hlt' | rfl | hgt'
    · rw [scol_of_lt hlt'] at heq; cases heq
    · rw [(scol_eq_none_iff x' x').mpr rfl] at heq; cases heq
    · rw [scol_of_gt hgt'] at heq
      have hcol : colOrd m (h + 1) y x hgt = colOrd m (h + 1) y' x' hgt' :=
        (Prod.mk.inj (Option.some.inj heq)).2
      have hne' : y' ≠ x' := fun h0 => wordLT_irrefl m (h + 1) y' (h0 ▸ hgt')
      have h1 : firstDiff y x hne.symm = firstDiff y' x' hne' :=
        congrArg (fun c : Color m (h + 1) => c.1) hcol
      have h2 : y (firstDiff y x hne.symm) = y' (firstDiff y' x' hne') :=
        congrArg (fun c : Color m (h + 1) => c.2.1) hcol
      have h3 : x (firstDiff y x hne.symm) = x' (firstDiff y' x' hne') :=
        congrArg (fun c : Color m (h + 1) => c.2.2.1) hcol
      rw [hfd_rev] at h1 h2 h3
      rw [← h1] at h2 h3
      exact ⟨h3.symm, h2.symm⟩

/-! ### Coordinate paths descending from `A_H` to `A_h` -/

/-- A sequence of coordinate projections descending from `Word m h` to `Word m h'`. -/
inductive CoordPath (m : ℕ) : ℕ → ℕ → Type
  | nil {h : ℕ} : CoordPath m h h
  | snoc {h h' : ℕ} (π : CoordPath m h (h' + 1)) (j : Fin m) : CoordPath m h h'

/-- Evaluate a coordinate path on a word `x ∈ Word m h`. -/
@[expose] def applyPath {m : ℕ} : ∀ {h h' : ℕ}, CoordPath m h h' → Word m h → Word m h'
  | _, _, .nil, x => x
  | _, _, .snoc π j, x => (applyPath π x) j

/-- Iterated Equation (3): equal signed colors at level `h` imply equal signed colors after
applying any coordinate path `π : CoordPath m h h'`. -/
theorem scol_applyPath {m : ℕ} : ∀ {h h' : ℕ} (π : CoordPath m h h') {x y x' y' : Word m h},
    scol m h x y = scol m h x' y' →
    scol m h' (applyPath π x) (applyPath π y) = scol m h' (applyPath π x') (applyPath π y')
  | _, _, .nil, _, _, _, _, heq => by
    simp only [applyPath]; exact heq
  | _, _, .snoc π j, _, _, _, _, heq => by
    simp only [applyPath]; exact scol_coord (scol_applyPath π heq) j

/-! ### Equation (2): Explicit upper bound `t_H ≤ 2 ^ ((2H + 5) m^H)` -/

theorem mul_three_pow_le_two_pow {m : ℕ} (hm : 2 ≤ m) :
    m * 3 ^ m ≤ 2 ^ (5 * (m - 1)) := by
  have hm_le : m ≤ 2 ^ (m - 1) := by
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k ≤ 1
      · have hk1 : k = 1 := by omega
        subst hk1; decide
      · have h1 : k ≤ 2 ^ (k - 1) := ih (by omega)
        have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        simp only [Nat.add_sub_cancel]
        omega
  have h3_le : 3 ^ m ≤ 2 ^ (4 * (m - 1)) := by
    calc 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by omega) m
      _ = (2 ^ 2) ^ m := by norm_num
      _ = 2 ^ (2 * m) := by rw [← pow_mul]
      _ ≤ 2 ^ (4 * (m - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  calc m * 3 ^ m ≤ 2 ^ (m - 1) * 2 ^ (4 * (m - 1)) := Nat.mul_le_mul hm_le h3_le
    _ = 2 ^ ((m - 1) + 4 * (m - 1)) := (pow_add 2 _ _).symm
    _ = 2 ^ (5 * (m - 1)) := by congr 1; omega

theorem card_color_pos (m : ℕ) (hm : 1 ≤ m) : ∀ h : ℕ, 1 ≤ Fintype.card (Color m h)
  | 0 => by
    change 1 ≤ Fintype.card Unit
    simp
  | h + 1 => by
    have ih := card_color_pos m hm h
    change 1 ≤ Fintype.card (Fin m × Word m h × Word m h × (Fin m → Option (Bool × Color m h)))
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_option,
      Fintype.card_bool, card_word]
    have h1 : 1 ≤ 2 ^ (m ^ (h + 1)) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ (2 * Fintype.card (Color m h) + 1) ^ m := Nat.one_le_pow _ _ (by omega)
    exact Nat.mul_pos hm (Nat.mul_pos h1 (Nat.mul_pos h1 h2))

theorem card_color_le_tight {m : ℕ} (hm : 2 ≤ m) :
    ∀ h : ℕ, Fintype.card (Color m h) ≤ 2 ^ ((2 * h + 5) * m ^ h - 5)
  | 0 => by
    change Fintype.card Unit ≤ 2 ^ ((2 * 0 + 5) * m ^ 0 - 5)
    simp
  | h + 1 => by
    have ih := card_color_le_tight hm h
    have hpos : 1 ≤ Fintype.card (Color m h) := card_color_pos m (by omega) h
    have hcard : Fintype.card (Color m (h + 1)) =
        m * (2 ^ (m ^ (h + 1)) * 2 ^ (m ^ (h + 1))) *
          (2 * Fintype.card (Color m h) + 1) ^ m := by
      change Fintype.card (Fin m × Word m h × Word m h × (Fin m → Option (Bool × Color m h))) = _
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_option,
        Fintype.card_bool, card_word]
      ring
    have h3t : 2 * Fintype.card (Color m h) + 1 ≤ 3 * Fintype.card (Color m h) := by omega
    have hmh : 1 ≤ m ^ h := Nat.one_le_pow h m (by omega)
    have hge5 : 5 ≤ (2 * h + 5) * m ^ h := by nlinarith
    have hexp : 5 * (m - 1) + 2 * m ^ (h + 1) + ((2 * h + 5) * m ^ h - 5) * m =
        (2 * (h + 1) + 5) * m ^ (h + 1) - 5 := by
      have hm1 : m ^ (h + 1) = m ^ h * m := pow_succ m h
      have h1m : 1 ≤ m := by omega
      have hge5m : 5 * m ≤ (2 * h + 5) * m ^ h * m := Nat.mul_le_mul_right m hge5
      have hge5' : 5 ≤ (2 * (h + 1) + 5) * (m ^ h * m) := by nlinarith
      rw [Nat.sub_mul, hm1]
      zify [h1m, hge5m, hge5']
      ring
    rw [hcard]
    calc m * (2 ^ (m ^ (h + 1)) * 2 ^ (m ^ (h + 1))) * (2 * Fintype.card (Color m h) + 1) ^ m
        ≤ m * 2 ^ (2 * m ^ (h + 1)) * (3 * Fintype.card (Color m h)) ^ m := by
          have hsq : 2 ^ (m ^ (h + 1)) * 2 ^ (m ^ (h + 1)) = 2 ^ (2 * m ^ (h + 1)) := by
            rw [← pow_add, two_mul]
          rw [hsq]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3t m)
      _ = (m * 3 ^ m) * 2 ^ (2 * m ^ (h + 1)) * (Fintype.card (Color m h)) ^ m := by
          rw [mul_pow]; ring
      _ ≤ 2 ^ (5 * (m - 1)) * 2 ^ (2 * m ^ (h + 1)) *
            (2 ^ ((2 * h + 5) * m ^ h - 5)) ^ m := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_right _ (mul_three_pow_le_two_pow hm)
          · exact Nat.pow_le_pow_left ih m
      _ = 2 ^ (5 * (m - 1) + 2 * m ^ (h + 1) + ((2 * h + 5) * m ^ h - 5) * m) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
      _ = 2 ^ ((2 * (h + 1) + 5) * m ^ (h + 1) - 5) := by rw [hexp]

/-- **Equation (2) (`arXiv:2612.11800`)**: For every `m ≥ 2` and `H : ℕ`, the recursive edge
coloring `c_H` on `A_H` uses at most `2 ^ ((2 * H + 5) * m ^ H)` colors. -/
theorem card_color_le {m : ℕ} (hm : 2 ≤ m) (H : ℕ) :
    Fintype.card (Color m H) ≤ 2 ^ ((2 * H + 5) * m ^ H) :=
  le_trans (card_color_le_tight hm H) (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))

end OddRamseyCliques
