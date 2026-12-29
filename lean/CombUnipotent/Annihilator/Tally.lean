import CombUnipotent.Annihilator.ProjectiveInput

/-! # Multiplicity sums and cancellation of a square system of rows -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module
open scoped Classical

theorem sum_delta {L : Type} [DecidableEq L] (m : Multiset L) (a : L) :
    (m.map fun x ↦ if x = a then (1 : ℂ) else 0).sum = (m.count a : ℂ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons x m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih]
    by_cases h : x = a
    · simp [h,add_comm]
    simp [h,Ne.symm h]

theorem weightSum_coord {L : Type} [DecidableEq L] (m : Multiset L) (a : L) :
    (irrBasis L).coord a (weightSum m) = (m.count a : ℂ) := by
  rw [weightSum,map_multiset_sum,Multiset.map_map]
  simpa only [Function.comp_def,Basis.coord_apply,Basis.repr_self_apply] using sum_delta m a

/-- Count the terms whose names lie in an injective list of possible hits. -/
theorem sum_hits {L G V : Type} [DecidableEq L] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (m : Multiset L) (a : G → L) (ha : Function.Injective a)
    (v : L → V) (hz : ∀ x, (∀ g, x ≠ a g) → v x = 0) :
    (m.map v).sum = ∑ g, (m.count (a g) : ℂ) • v (a g) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons x m ih =>
    have b : v x = ∑ g, if x = a g then v (a g) else 0 := by
      by_cases h : ∃ g, x = a g
      · obtain ⟨g,rfl⟩ := h
        simp [ha.eq_iff]
      · push Not at h
        rw [hz x h]
        exact (Finset.sum_eq_zero (fun i _ ↦ ite_eq_right (h i))).symm
    rw [Multiset.map_cons,Multiset.sum_cons,ih,b,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases h : x = a g
    · simp [h,add_smul,add_comm]
    simp [h,Ne.symm h]

theorem sum_over_labels {I J V : Type} [Fintype J] [AddCommGroup V] [Module ℂ V]
    (b : Basis I ℂ V) (j : J → I) (hj : Function.Injective j) (x : V)
    (h : x ∈ basal b (Set.range j)) : x = ∑ a, b.coord (j a) x • b (j a) := by
  apply b.ext_elem_iff.mpr
  intro i
  by_cases hi : i ∈ Set.range j
  · obtain ⟨a,rfl⟩ := hi
    simp [map_sum,Basis.coord_apply,Finsupp.single_apply,hj.eq_iff]
  · have hz := not_ne_iff.mp (fun hn ↦ hi ((in_basal _ _ _).mp h i hn))
    have hn (a : J) : j a ≠ i := fun he ↦ hi ⟨a,he⟩
    simp [map_sum,hz,hn]

section Rows
variable {F S : Type} [Fintype S]

/-- The rows separate the columns already after taking virtual characters. -/
def SeparatingRows (w : F → S → ℂ) : Prop :=
  ∀ z, ∃ (n : ℕ) (b : Fin n → F) (a : Fin n → ℂ),
    ∀ t, ∑ i, a i * w (b i) t = if t = z then 1 else 0

theorem SeparatingRows.kernel {w : F → S → ℂ} (h : SeparatingRows w)
    (x : S → ℂ) (hx : ∀ f, ∑ z, w f z * x z = 0) : x = 0 := by
  funext z
  obtain ⟨n,b,a,ha⟩ := h z
  have e : ∑ i, a i * (∑ t, w (b i) t * x t) = 0 := by simp [hx]
  simp_rw [Finset.mul_sum,← mul_assoc] at e
  rw [Finset.sum_comm] at e
  simp_rw [← Finset.sum_mul,ha] at e
  simpa using e

/-- If W = N D with D square and W separates the columns, then N has
trivial kernel. The row set F need not be finite. -/
theorem cancel_rows (w n : F → S → ℂ) (d : S → S → ℂ)
    (sep : SeparatingRows w) (h : ∀ f z, w f z = ∑ y, n f y * d z y)
    (x : S → ℂ) (hx : ∀ f, ∑ y, n f y * x y = 0) : x = 0 := by
  let a : Module.End ℂ (S → ℂ) :=
    { toFun := fun t y ↦ ∑ z, d z y * t z
      map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c t
        funext i
        simp [Finset.mul_sum,mul_left_comm] }
  have he (f : F) (t : S → ℂ) :
      ∑ z, w f z * t z = ∑ y, n f y * a t y := by
    simp_rw [h,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
  have hi : Function.Injective a := by
    apply injective_iff_map_eq_zero _ |>.mpr
    intro t ht
    exact sep.kernel t fun f ↦ by rw [he,ht]; simp
  obtain ⟨t,rfl⟩ := (LinearMap.surjective_of_injective hi) x
  have ht := sep.kernel t fun f ↦ by rw [he]; exact hx f
  rw [ht,map_zero]

theorem cancel_classes {J : Type} (w n : F → S → ℂ) (d : S → S → ℂ)
    (sep : SeparatingRows w) (h : ∀ f z, w f z = ∑ y, n f y * d z y)
    (a b : S → KGroup J) (e : ∀ f, ∑ y, n f y • a y = ∑ y, n f y • b y) : a = b := by
  funext y
  apply (irrBasis J).ext_elem_iff.mpr
  intro j
  let c := (irrBasis J).coord j
  have hc : (fun z ↦ c (a z) - c (b z)) = 0 := by
    apply cancel_rows w n d sep h
    intro f
    simp only [mul_sub,Finset.sum_sub_distrib,sub_eq_zero]
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg c (e f)
  exact sub_eq_zero.mp (congrFun hc y)

end Rows
end BMSZ.Counting.Continuation.AV
