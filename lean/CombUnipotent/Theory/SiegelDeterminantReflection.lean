import CombUnipotent.Theory.SiegelDeterminantKernel
import CombUnipotent.Cartans.RealMatrixDetLine

/-! # A determinant-minus-one compact element fixing any real phase point -/

noncomputable section

namespace BMSZ.Theory.SiegelDeterminant
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open ClassicalSpace Analysis.Symplectic.Two.Inactive Analysis.Polar.Conjugacy
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} (he : C.ε = 1) (hd : C.d = 1)
  (h : finrank ℂ W < finrank ℂ (Fock.P C)) {f : V →ₗ[ℂ] W} (hf : C.homJ D f = f)

variable (q : C.IsHoweDual D)
include he hd h hf

theorem reflection :
    ∃ a : C.realGroup, a.val ∈ C.compactGroup ∧ Fock.full a = -1 ∧ (pair q a 1).val f = f := by
  obtain ⟨x,hx,hf'⟩ := unit_kernel he hd h hf
  obtain ⟨a,ha,he'⟩ := hx.reflection hd (map_one _)
  refine ⟨a,ha,?_,?_⟩
  · have he : a.val.toLinearMap = phaseLine C x (-1) := LinearMap.ext he'
    rw [Fock.full,he,C.det_phase hx.unit]
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := a.val.surjective v
  change f (a.val.symm (a.val u)) = f (a.val u)
  rw [LinearEquiv.symm_apply_apply,he',phaseLine_apply,map_add,map_smul,hf',smul_zero,add_zero]

end BMSZ.Theory.SiegelDeterminant
