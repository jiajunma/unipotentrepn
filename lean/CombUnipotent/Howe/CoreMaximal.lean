import CombUnipotent.Howe.CoreDimension

/-! # The isometry core of a maximal two-sided ideal -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Counting.Continuation AV AV.DualSpace
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical
open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Symbols
attribute [local instance 2000] LieRing.ofAssociativeRing


theorem simultaneous_unit {R : Type} [Ring R] (M : TwoSidedIdeal R)
    (T : Set (TwoSidedIdeal R)) (ht : T.Finite)
    (h : ∀ J ∈ T, ∃ u ∈ J, 1-u ∈ M) : ∃ u ∈ sInf T, 1-u ∈ M := by
  induction T, ht using Set.Finite.induction_on with
  | empty =>
    refine ⟨1,by rw [sInf_empty]; trivial,?_⟩
    rw [sub_self]
    exact M.zero_mem
  | @insert J T _ _ ih =>
    obtain ⟨x,hx,hx'⟩ := h J (Set.mem_insert _ _)
    obtain ⟨y,hy,hy'⟩ := ih fun A ha ↦ h A (Set.mem_insert_of_mem _ ha)
    rw [sInf_insert]
    refine ⟨x*y,⟨J.mul_mem_right x y hx,(sInf T).mul_mem_left x y hy⟩,?_⟩
    have e := M.mul_mem_left x _ hy'
    rw [mul_sub,mul_one] at e
    rw [← sub_add_sub_cancel (1 : R) x (x*y)]
    exact M.add_mem hx' e

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  {J M : TwoSidedIdeal (algebra Q)}

theorem translate_unit (hj : IsCoatom J)
    (hs : ∀ g : Q.isometryGroup, ∀ u ∈ M, twist g u ∈ M) (hne : ¬ M ≤ J)
    (g : Q.isometryGroup) : ∃ u ∈ translate g J, 1-u ∈ M := by
  have e : J ⊔ M = ⊤ := hj.2 _ (lt_of_le_not_ge le_sup_left fun h ↦ hne (le_sup_right.trans h))
  obtain ⟨x,hx,y,hy,he⟩ := (TwoSidedIdeal.mem_sup (I := J) (J := M) (x := 1)).mp
    (by rw [e]; trivial)
  refine ⟨twist g⁻¹ x,?_,?_⟩
  · rwa [mem_translate,← twist_mul,mul_inv_cancel,twist_one]
  have h : 1-x = y := sub_eq_iff_eq_add.mpr (by rw [add_comm,he])
  rw [← map_one (twist g⁻¹),← map_sub,h]
  exact hs _ _ hy

variable [FiniteDimensional ℂ V] {K : Set (algebra Q)}

/-- No simplicity after restriction to the Lie algebra is needed. -/
theorem maximal_core (hs : ∀ g : Q.isometryGroup, ∀ u ∈ K, twist g u ∈ K)
    (hj : IsCoatom J) (hk : K ⊆ J) : Maximal (StableOver K) (core J) := by
  refine ⟨core_over _ hs hj.1 hk,?_⟩
  intro M hM hle u hu
  have hm : M ≤ J := by
    by_contra hn
    obtain ⟨x,hx,hx'⟩ := simultaneous_unit M _ (finite_conjugates Q J) (by
      rintro _ ⟨g,rfl⟩
      exact translate_unit hj hM.2.2 hn g)
    have hy := hle (show x ∈ core J from hx)
    apply hM.1
    apply M.one_mem_iff.mp
    simpa only [sub_add_cancel] using M.add_mem hx' hy
  exact (mem_core J u).mpr fun g ↦ hm (hM.2.2 g u hu)

theorem greatest_le_maximal (hs : ∀ g : Q.isometryGroup, ∀ u ∈ K, twist g u ∈ K)
    (hM : IsGreatest {I | StableOver K I} M) (hj : IsCoatom J) (hk : K ⊆ J) : M ≤ J := by
  have h := maximal_core hs hj hk
  exact (h.2 hM.1 (hM.2 h.1)).trans (core_le J)

end BMSZ.AC.Isometry
