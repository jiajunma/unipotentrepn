import CombUnipotent.LeviExtension.LineResidue
import CombUnipotent.LeviExtension.LineFibre

/-! # Local block coordinates on the full quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
open Columns CompactLift
namespace LocalEvaluation

variable [Module Scalars X] [IsScalarTower ℂ Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  (E : LocalEvaluation M Y) {A : Submodule Plane Y}

variable (hk : Stable E.ρ A) (hd : Preserves E.D A)
  {ι : Type} (d : X →ₗ[Scalars] (ι → Scalars))

/-- The coordinate map at zero on the ambient local module. -/
def reduceCoordinates : X →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i ↦ residueLinear.comp
    (((LinearMap.proj i).comp d).restrictScalars ℂ)

theorem reduce_zero : (E.lattice hk hd).z.range ≤ (reduceCoordinates d).ker := by
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker]
  funext i
  change residue (d ((E.lattice hk hd).z x) i) = 0
  rw [E.parameter_action hk hd,map_smul,Pi.smul_apply,smul_eq_mul,map_mul,residue_parameter,zero_mul]

def coordinates : (X ⧸ (E.lattice hk hd).z.range) →ₗ[ℂ] (ι → ℂ) :=
  (E.lattice hk hd).z.range.liftQ (reduceCoordinates d) (E.reduce_zero hk hd d)

theorem coordinates_atZero (π : Y →ₗ[Plane] (ι → Plane))
    (h : ∀ y i, d (E.e y) i = coeffMap (atFibre (π y i))) (y : Y) (i : ι) :
    MvPolynomial.eval ![1,0] (π y i) = E.coordinates hk hd d (E.atZero hk hd y) i := by
  change _ = residue (d (E.e y) i)
  rw [h,residue_at_point]

theorem coordinates_onto (π : Y →ₗ[Plane] (ι → Plane)) (b : (ι → Plane) →ₗ[Plane] Y)
    (hb : ∀ v, π (b v) = v)
    (h : ∀ y i, d (E.e y) i = coeffMap (atFibre (π y i))) :
    Function.Surjective (E.coordinates hk hd d) := by
  intro v
  refine ⟨E.atZero hk hd (b (fun i ↦ MvPolynomial.C (v i))),?_⟩
  funext i
  rw [← E.coordinates_atZero hk hd d π h,hb,MvPolynomial.eval_C]

end LocalEvaluation
end BMSZ.Theory.LeviExtension
