import CombUnipotent.Theory.WavefrontBoundaryFrame

/-! # Scaling of tangent spaces and the Kirillov form -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℝ}

theorem orbitDifferential_scale (X : Module.End ℂ V) (t : ℝ) (v : Chart V) :
    orbitDifferential (t • X) v = t • orbitDifferential X v := by
  obtain ⟨Z,rfl⟩ := chart.surjective v
  rw [orbitDifferential_eval,orbitDifferential_eval,← Complex.coe_smul,← Complex.coe_smul,
    mul_smul_comm,smul_mul_assoc,← smul_sub,map_smul]

def scaleVector (C : ClassicalSpace V) (X : Module.End ℂ V) (t : ℝ) :
    orbitTangent C X →ₗ[ℝ] orbitTangent C (t • X) :=
  (t • (orbitTangent C X).subtype).codRestrict _ fun v ↦ by
    obtain ⟨a,rfl⟩ := orbitVector_onto C X v
    exact ⟨a.val,a.prop,orbitDifferential_scale X t a.val⟩

theorem scaleVector_val (t : ℝ) (v : orbitTangent C X) :
    (scaleVector C X t v).val = t • v.val := rfl

def scaleTransport (C : ClassicalSpace V) (X : Module.End ℂ V) {t : ℝ} (ht : t ≠ 0) :
    orbitTangent C X ≃ₗ[ℝ] orbitTangent C (t • X) :=
  LinearEquiv.ofBijective (scaleVector C X t) (by
    constructor
    · intro x y he
      exact Subtype.ext (smul_right_injective _ ht (congrArg Subtype.val he))
    intro v
    obtain ⟨a,rfl⟩ := orbitVector_onto C (t • X) v
    exact ⟨orbitVector C X a,Subtype.ext (orbitDifferential_scale X t a.val).symm⟩)

theorem scaleTransport_val (ht : t ≠ 0) (v : orbitTangent C X) :
    (scaleTransport C X ht v).val = t • v.val := rfl

theorem kirillov_scale (ht : t ≠ 0) (u v : orbitTangent C X) :
    kirillov C (t • X) (scaleTransport C X ht u) (scaleTransport C X ht v) =
      t * kirillov C X u v := by
  obtain ⟨a,rfl⟩ := orbitVector_onto C X u
  rw [kirillov_apply _ _ (show orbitDifferential _ a.val =
    (scaleTransport C X ht (orbitVector C X a)).val from orbitDifferential_scale X t _),
    kirillov_vector,scaleTransport_val,map_smul,smul_eq_mul]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
