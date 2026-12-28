import CombUnipotent.Theory.WavefrontFourierReal
import CombUnipotent.Theory.WavefrontVerticalCoordinates

/-! # The actual real block and its ambient additive Haar measure -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

theorem diagonal_add (A B : Module.End ℂ P) (Y Z : Module.End ℂ (middle C P)) :
    hp.diagonal A Y + hp.diagonal B Z = hp.diagonal (A+B) (Y+Z) := by
  ext x
  obtain ⟨⟨x,y,z⟩,rfl⟩ := hp.coordinates.surjective x
  rw [LinearMap.add_apply,diagonal_apply,diagonal_apply,diagonal_apply,← map_add]
  have h : hp.partnerEnd (A+B) z = hp.partnerEnd A z + hp.partnerEnd B z := by
    apply hp.dualPartner.injective
    ext u
    change pair C P u (hp.partnerEnd (A+B) z) = pair C P u (hp.partnerEnd A z + hp.partnerEnd B z)
    rw [partner_end,map_add,partner_end,partner_end,LinearMap.add_apply,map_add,
      LinearMap.add_apply,neg_add]
  simp only [Prod.mk_add_mk,LinearMap.add_apply,h]

theorem diagonal_zero : hp.diagonal 0 0 = 0 := by
  simpa only [zero_smul] using (diagonal_scalar hp 0 0 0).symm

def realBlocks : Submodule ℝ (Chart V) where
  carrier := {x | Block hp x}
  zero_mem' := ⟨(realLie C).zero_mem,0,0,by rw [map_zero,diagonal_zero]⟩
  add_mem' := by
    rintro x y ⟨hx,A,Y,hA⟩ ⟨hy,B,Z,hB⟩
    exact ⟨(realLie C).add_mem hx hy,A+B,Y+Z,by rw [map_add,hA,hB,diagonal_add]⟩
  smul_mem' := fun t _ h ↦ Block.scale h t

theorem blocks_supported (μ : Measure (realBlocks hp)) :
    ∀ᵐ x ∂ambientHaar μ, Block hp x :=
  ambient_supported μ

theorem matrix_supported (C : ClassicalSpace V) (μ : Measure (realLie C)) :
    ∀ᵐ x ∂ambientHaar μ, RealElement C (chart.symm x) :=
  ambient_supported μ

end BMSZ.Theory.WavefrontRow.Incidence.Germs
