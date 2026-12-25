import CombUnipotent.Orbit.Doubling

/-!
# Nilpotent diagrams and ranks of powers

We count chains directly using the filtration of the kernel by images
of powers. No choice of Jordan basis is needed. The dominance order
on transposed lists is equivalent to simultaneous rank inequalities.
-/

noncomputable section

namespace BMSZ.Orbit
open LinearMap Module

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [FiniteDimensional ℂ U] {xs ys : DualPart}

def powerRank (T : Module.End ℂ V) (i : ℕ) := finrank ℂ (range (T ^ i))

def column (T : Module.End ℂ V) (i : ℕ) :=
  finrank ℂ (ker T ⊓ range (T ^ i) : Submodule ℂ V)

def jordanColumns (T : Module.End ℂ V) (l : ℕ) : DualPart :=
  (List.range l).map (column T)

def HasColumns (T : Module.End ℂ V) (xs : DualPart) : Prop :=
  ∀ i, powerRank T i = (xs.drop i).sum

omit [FiniteDimensional ℂ V] in
theorem image_pow_le (T : Module.End ℂ V) {i j : ℕ} (h : i ≤ j) :
    range (T ^ j) ≤ range (T ^ i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, Module.End.mul_eq_comp]
  exact range_comp_le_range _ _

theorem column_antitone (T : Module.End ℂ V) : Antitone (column T) :=
  fun _ _ h ↦ Submodule.finrank_mono (inf_le_inf_left _ (image_pow_le T h))

theorem jordan_sorted (T : Module.End ℂ V) (l : ℕ) : (jordanColumns T l).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [jordanColumns, List.getElem_map, List.getElem_range]
  exact column_antitone T hij.le

theorem rank_step (T : Module.End ℂ V) (i : ℕ) :
    powerRank T i = column T i + powerRank T (i+1) := by
  let P := range (T ^ i)
  have hh := (T.domRestrict P).finrank_range_add_finrank_ker
  have hc : (ker T).comap P.subtype = (ker T ⊓ P).comap P.subtype := by
    ext x
    exact ⟨fun hx ↦ ⟨hx,x.property⟩,fun hx ↦ hx.1⟩
  rw [ker_domRestrict, hc, (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq,
    range_domRestrict] at hh
  rw [powerRank, column, powerRank, pow_succ', Module.End.mul_eq_comp, range_comp, add_comm]
  exact hh.symm

omit [FiniteDimensional ℂ V] in
@[simp] theorem rank_zero (T : Module.End ℂ V) : powerRank T 0 = finrank ℂ V := by
  rw [powerRank, pow_zero]
  change finrank ℂ ↥(range (LinearMap.id : V →ₗ[ℂ] V)) = _
  rw [LinearMap.range_id, finrank_top]

theorem drop_step (xs : DualPart) (i : ℕ) :
    (xs.drop i).sum = xs.getD i 0 + (xs.drop (i+1)).sum := by
  rw [sum_split (xs.drop i), ← List.drop_one, List.drop_drop]
  simp [first, List.getD, List.getElem?_drop]

variable {T : Module.End ℂ V} {l : ℕ}

omit [FiniteDimensional ℂ V] in
theorem HasColumns.size (h : HasColumns T xs) : xs.sum = finrank ℂ V := by
  simpa using (h 0).symm

theorem HasColumns.height (h : HasColumns T xs) (i : ℕ) :
    xs.getD i 0 = column T i := by
  have hr := rank_step T i
  rw [h, h, drop_step xs i] at hr
  omega

theorem HasColumns.nilpotent (h : HasColumns T xs) : IsNilpotent T := by
  have he := h xs.length
  simp only [powerRank, List.drop_length, List.sum_nil] at he
  exact ⟨xs.length, range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)⟩

theorem HasColumns.unique (h : HasColumns T xs) (g : HasColumns T ys) (i : ℕ) :
    xs.getD i 0 = ys.getD i 0 := (h.height i).trans (g.height i).symm

omit [FiniteDimensional ℂ V] in
theorem nilpotent_column (h : T ^ l = 0) (i : ℕ) :
    (jordanColumns T l).getD i 0 = column T i := by
  by_cases hi : i < l
  · simp [jordanColumns, List.getD, List.getElem?_range hi]
  · have he := pow_eq_zero_of_le (Nat.le_of_not_gt hi) h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [jordanColumns]; omega)]
    rw [column, he, range_zero, inf_bot_eq, finrank_bot]; rfl

theorem nilpotent_columns (h : T ^ l = 0) : HasColumns T (jordanColumns T l) := by
  intro i
  by_cases hi : i ≤ l
  · induction hi using Nat.decreasingInduction with
    | self =>
      rw [powerRank, h, range_zero, finrank_bot, List.drop_eq_nil_of_le]
      · rfl
      · simp [jordanColumns]
    | of_succ i _ ih => rw [rank_step, drop_step, nilpotent_column h, ih]
  · have he := pow_eq_zero_of_le (by omega : l ≤ i) h
    rw [powerRank, he, range_zero, finrank_bot, List.drop_eq_nil_of_le]
    · rfl
    · simp [jordanColumns]; omega

/-- The common dominance order used for orbit induction and the rank bounds. -/
theorem dominates_iff_ranks (h : xs.sum = ys.sum) :
    Dominates xs ys ↔ ∀ i, (ys.drop i).sum ≤ (xs.drop i).sum := by
  unfold Dominates
  apply forall_congr'
  intro i
  have := List.sum_take_add_sum_drop xs i
  have := List.sum_take_add_sum_drop ys i
  omega

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem power_swap (A : V →ₗ[ℂ] W) (B : W →ₗ[ℂ] V) (j : ℕ) :
    (A.comp B) ^ (j+1) = A.comp (((B.comp A) ^ j).comp B) := by
  induction j with
  | zero => ext; simp
  | succ j ih =>
    rw [pow_succ ((A.comp B)) (j+1), ih, pow_succ (B.comp A)]
    ext; rfl

/-- Both moment maps obey the shifted rank inequality, including on
the boundary where one of the factors has a nontrivial kernel. -/
theorem rank_swap (A : V →ₗ[ℂ] W) (B : W →ₗ[ℂ] V) (j : ℕ) :
    powerRank (A.comp B) (j+1) ≤ powerRank (B.comp A) j := by
  rw [powerRank, power_swap, range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    (Submodule.finrank_mono (range_comp_le_range _ _))

end BMSZ.Orbit
