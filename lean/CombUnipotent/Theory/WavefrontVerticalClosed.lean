import CombUnipotent.Theory.WavefrontVerticalCartan

/-! # Polynomial equations defining the compact matrices -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

def realCentralizers (C : ClassicalSpace V) : Submodule ℝ (Chart V) where
  carrier := {x | C.IsReal (chart.symm x) ∧ ∀ v, C.L (chart.symm x v) = chart.symm x (C.L v)}
  zero_mem' := by simp [IsReal]
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    constructor
    · intro x; simp only [map_add,LinearMap.add_apply,ha x,hb x]
    intro x; simp only [map_add,LinearMap.add_apply,ha' x,hb' x]
  smul_mem' := by
    rintro a x ⟨hx,hx'⟩
    constructor
    · intro v
      simp only [← Complex.coe_smul,map_smul,LinearMap.smul_apply,map_smulₛₗ,Complex.conj_ofReal,hx v]
    intro v
    simp only [← Complex.coe_smul,map_smul,LinearMap.smul_apply,hx' v]

theorem compact_range (C : ClassicalSpace V) :
    Set.range (compactMatrix (C := C)) =
      (realCentralizers C : Set (Chart V)) ∩
      {x | matrixMul (adjointMatrix C x) x = chart (1 : Module.End ℂ V)} := by
  ext x
  obtain ⟨X,rfl⟩ := chart.surjective x
  have adj : adjointMatrix C (chart X) = chart (C.bilAdjoint C X) := by
    simp [adjointMatrix]
  have hh : chart X ∈ realCentralizers C ↔ C.IsReal X ∧ ∀ x, C.L (X x) = X (C.L x) := by
    change (C.IsReal (chart.symm (chart X)) ∧ _) ↔ _
    rw [LinearEquiv.symm_apply_apply]
  rw [Set.mem_inter_iff, SetLike.mem_coe,hh]
  change _ ↔ _ ∧ matrixMul (adjointMatrix C (chart X)) (chart X) = _
  rw [adj,matrixMul_apply,chart.injective.eq_iff]
  constructor
  · rintro ⟨k,h⟩
    have he : k.val.toLinearMap = X := chart.injective h
    subst X
    refine ⟨⟨k.prop.1.2,k.prop.2⟩,?_⟩
    apply chart.injective
    rw [← matrixMul_apply]
    change matrixMul (chart (C.bilAdjoint C k.val.toLinearMap)) (compactMatrix k) = _
    rw [← adj,← h,← compactMatrix_inv,← compactMatrix_mul,inv_mul_cancel]
    rfl
  rintro ⟨⟨hj,hl⟩,hm⟩
  have hi : Function.Injective X := by
    refine Function.LeftInverse.injective (g := C.bilAdjoint C X) ?_
    intro v
    exact DFunLike.congr_fun hm v
  let e := LinearEquiv.ofBijective X ⟨hi,(LinearMap.injective_iff_surjective).mp hi⟩
  refine ⟨⟨e,⟨⟨?_,hj⟩,hl⟩⟩,rfl⟩
  intro x y
  change C.B (X x) (X y) = _
  rw [← C.bilAdjoint_spec]
  exact congrArg (C.B x) (DFunLike.congr_fun hm y)

theorem compact_range_closed (C : ClassicalSpace V) :
    IsClosed (Set.range (compactMatrix (C := C))) := by
  rw [compact_range]
  apply (realCentralizers C).isClosed_of_finiteDimensional.inter
  have hc := (matrixMul_continuous (V := V)).comp
    ((adjointMatrix C).continuous_of_finiteDimensional.prodMk continuous_id')
  simp only [Function.comp_def,Function.uncurry] at hc
  exact isClosed_eq hc continuous_const

end BMSZ.Theory.WavefrontRow.Incidence.Germs
