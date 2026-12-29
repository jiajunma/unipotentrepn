import CombUnipotent.Homogeneous.KernelSign
import CombUnipotent.Analysis.IntegralLeviVelocity

/-! # Differentiating regular matrix functions on a centralizer curve -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable [FiniteDimensional ℂ V] {x p : Module.End ℂ V} {k : ℂ → G}


theorem curve_coordinate (h : Curve s x p k) (l : Module.Dual ℂ (Module.End ℂ V)) :
    HasDerivAt (fun z ↦ l (s.rep (k z)).toLinearMap) (l p) 0 := by
  let b := Module.finBasis ℂ V
  let a (j : Fin (finrank ℂ V)) : Module.Dual ℂ V :=
    l ∘ₗ (LinearMap.smulRightₗ (b.coord j))
  have he (T : Module.End ℂ V) : l T = ∑ j, a j (T (b j)) := by
    change l T = ∑ j, l (LinearMap.smulRightₗ (b.coord j) (T (b j)))
    rw [← map_sum]
    congr 1
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    change T v = ∑ j, b.repr v j • T (b j)
    simpa only [map_sum,map_smul] using (congrArg T (b.sum_repr v)).symm
  simp_rw [he]
  exact HasDerivAt.fun_sum (fun j _ ↦ h.velocity (b j) (a j))

theorem curve_polynomial (h : Curve s x p k) (P : Moment.Poly V) :
    DifferentiableAt ℂ (fun z ↦ ev (s.rep (k z)).toLinearMap P) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [ev,MvPolynomial.eval_C]
    exact differentiableAt_const _
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X q l hq =>
    simp only [map_mul]
    refine hq.mul ?_
    simp only [ev,MvPolynomial.eval_X]
    exact (curve_coordinate h l).differentiableAt

theorem curve_vacuum_square (hs : AC.ClassicalCover s) (h : Curve s x p k) :
    DifferentiableAt ℂ (fun z ↦ s.vacuum (k z) ^ 2) 0 := by
  obtain ⟨P,hP⟩ := hs.square
  simp_rw [← hP]
  exact curve_polynomial h P

end BMSZ.Homogeneous
