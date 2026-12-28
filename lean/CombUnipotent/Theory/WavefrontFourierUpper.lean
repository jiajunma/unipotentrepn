import CombUnipotent.Theory.WavefrontFourierAdjoints

/-! # The strict upper projection of a real skew matrix -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

def upperPart (T : Module.End ℂ V) :=
  firstAxis hp * T * middleAxis hp + firstAxis hp * T * lastAxis hp +
    middleAxis hp * T * lastAxis hp

theorem upper_real (h : C.IsReal T) : C.IsReal (upperPart hp T) := by
  intro x
  simp only [upperPart,LinearMap.add_apply,mul_apply_eq_comp,map_add]
  rw [firstAxis_real hp,firstAxis_real hp,middleAxis_real hp,h,h,
    middleAxis_real hp,lastAxis_real hp]

theorem upper_skew (h : T ∈ C.g) : upperPart hp T ∈ C.g := by
  intro x y
  simp only [upperPart,LinearMap.add_apply,mul_apply_eq_comp,map_add]
  rw [adjoint_first,adjoint_first,adjoint_middle,← adjoint_last,← adjoint_last,
    ← adjoint_middle hp x]
  linear_combination h (middleAxis hp x) (lastAxis hp y) +
    h (lastAxis hp x) (lastAxis hp y) + h (lastAxis hp x) (middleAxis hp y)

theorem upper_strict (h : T ∈ C.g) : upperPart hp T ∈ Levi.strict C P := by
  refine ⟨upper_skew hp h,?_,?_⟩
  · intro x hx
    have e : hp.coordinates (⟨x,hx⟩,0,0) = x := by simp [coordinates_apply]
    rw [← e]
    simp only [upperPart,LinearMap.add_apply,mul_apply_eq_comp,middleAxis_coord,lastAxis_coord,
      Submodule.coe_zero,map_zero,add_zero]
  intro x hx
  obtain ⟨u,y,rfl⟩ := hp.split_perp hx
  have e : hp.coordinates (u,y,0) = u.val + y.val := by simp [coordinates_apply]
  rw [← e]
  simp only [upperPart,LinearMap.add_apply,mul_apply_eq_comp,middleAxis_coord,lastAxis_coord,
    Submodule.coe_zero,map_zero,add_zero]
  exact (hp.coordinates.symm (T y)).1.prop

theorem upper_member (h : RealElement C T) :
    chart (upperPart hp T) ∈ realRadical C P := by
  change chart.symm (chart _) ∈ Levi.strict C P ∧ C.IsReal (chart.symm (chart _))
  rw [LinearEquiv.symm_apply_apply]
  exact ⟨upper_strict hp h.skew,upper_real hp h.real⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
