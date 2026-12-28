import CombUnipotent.Theory.WavefrontTangentCentralizer

/-! # The real orbit tangent space and a linear lift of tangent vectors -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

omit [FiniteDimensional ℂ V] in
theorem bracket_real (ha : RealElement C T) (hx : RealElement C X) :
    RealElement C (T * X - X * T) := by
  refine ⟨C.lie_mem_g ha.skew hx.skew,fun v ↦ ?_⟩
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,map_sub]
  rw [ha.real,hx.real,hx.real,ha.real]

def orbitTangent (C : ClassicalSpace V) (X : Module.End ℂ V) : Submodule ℝ (Chart V) :=
  (realLie C).map (orbitDifferential X)

theorem tangent_real (hx : RealElement C X) : orbitTangent C X ≤ realLie C := by
  rintro _ ⟨a,ha,rfl⟩
  change RealElement C (chart.symm (chart _))
  rw [LinearEquiv.symm_apply_apply]
  exact bracket_real ha hx

theorem parabolic_tangent_le (C : ClassicalSpace V) (P : Submodule ℂ V)
    (X : Module.End ℂ V) : parabolicImage C P X ≤ orbitTangent C X := by
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,ha.1,rfl⟩

def orbitVector (C : ClassicalSpace V) (X : Module.End ℂ V) :
    realLie C →ₗ[ℝ] orbitTangent C X :=
  ((orbitDifferential X).domRestrict (realLie C)).codRestrict (orbitTangent C X)
    fun a ↦ ⟨a.val,a.prop,rfl⟩

theorem orbitVector_onto (C : ClassicalSpace V) (X : Module.End ℂ V) :
    Function.Surjective (orbitVector C X) := by
  rintro ⟨x,a,ha,rfl⟩
  exact ⟨⟨a,ha⟩,rfl⟩

def orbitLift (C : ClassicalSpace V) (X : Module.End ℂ V) :
    orbitTangent C X →ₗ[ℝ] realLie C :=
  ((orbitVector C X).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (orbitVector_onto C X))).choose

theorem orbitLift_right (u : orbitTangent C X) :
    orbitDifferential X (orbitLift C X u).val = u.val := by
  have h : orbitVector C X ∘ₗ orbitLift C X = LinearMap.id :=
    ((orbitVector C X).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (orbitVector_onto C X))).choose_spec
  exact congrArg Subtype.val (LinearMap.congr_fun h u)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
