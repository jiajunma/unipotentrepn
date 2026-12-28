import CombUnipotent.Theory.WavefrontVerticalNear

/-! # Real scaling preserves the specified block Lie algebra -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

theorem diagonal_scalar (a : ℂ) (A : Module.End ℂ P) (Y : Module.End ℂ (middle C P)) :
    a • hp.diagonal A Y = hp.diagonal (a • A) (a • Y) := by
  ext x
  obtain ⟨⟨x,y,z⟩,rfl⟩ := hp.coordinates.surjective x
  rw [LinearMap.smul_apply,diagonal_apply,diagonal_apply,← map_smul]
  have h : hp.partnerEnd (a • A) z = a • hp.partnerEnd A z := by
    apply hp.dualPartner.injective
    ext u
    change pair C P u (hp.partnerEnd (a • A) z) = pair C P u (a • hp.partnerEnd A z)
    rw [partner_end,map_smul,partner_end,LinearMap.smul_apply,map_smul,
      LinearMap.smul_apply,smul_neg]
  simp only [Prod.smul_mk,LinearMap.smul_apply,h]

theorem Block.scale {hp : Isotropic C P} {x : Chart V} (h : Block hp x) (t : ℝ) :
    Block hp (t • x) := by
  rw [← Complex.coe_smul]
  unfold Block
  rw [map_smul]
  refine ⟨⟨C.g.smul_mem _ h.1.skew,?_⟩,?_⟩
  · intro y
    simp only [LinearMap.smul_apply,map_smulₛₗ,Complex.conj_ofReal,h.1.real y]
  obtain ⟨A,Y,he⟩ := h.2
  rw [he]
  exact ⟨_,_,diagonal_scalar hp _ _ _⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
