import CombUnipotent.AC.GraphCokernel
import CombUnipotent.AC.WeightedTrace

/-! # The two quotient maps before the graded comparison -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

open MvPolynomial BMSZ.AC.Affine ClassicalSpace.MomentTangent
variable {δ : Type} [Fintype δ] (d : Affine.Frame Q δ)

open Filtered Filtered.Natural
variable {M : HC s X} (F : HC.Filtration M)
  (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
  (hs : ClassicalCover s)

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

namespace Model

/-- Balance over the source moment algebra and take compact coinvariants. -/
def projectRaw (Z : Model s t α β b) (u : Pol ι ⊗[ℂ] F.levels.Gr) :
    Theta (Poly V) (Poly W) a F.good.graded :=
  (diagonal (Poly V) (Poly W) a F.good.graded).mkQ
    (Graph.balance ℂ (Coordinate V) (Pol ι) F.levels.Gr u)

theorem projectRaw_onto : Function.Surjective (Z.projectRaw F) :=
  (diagonal _ _ _ _).mkQ_surjective.comp (Graph.balance_onto _ _ _ _)

theorem projectRaw_add (u v : Pol ι ⊗[ℂ] F.levels.Gr) :
    Z.projectRaw F (u+v) = Z.projectRaw F u + Z.projectRaw F v := by
  rw [projectRaw,map_add,map_add]; rfl

theorem projectRaw_zero : Z.projectRaw F 0 = 0 := by
  rw [projectRaw,map_zero,map_zero]

theorem projectRaw_sub (u v : Pol ι ⊗[ℂ] F.levels.Gr) :
    Z.projectRaw F (u-v) = Z.projectRaw F u - Z.projectRaw F v := by
  rw [projectRaw,map_sub,map_sub]; rfl

theorem projectRaw_tmul (p : Pol ι) (z : F.levels.Gr) :
    Z.projectRaw F (p ⊗ₜ[ℂ] z) =
      (diagonal (Poly V) (Poly W) a F.good.graded).mkQ (p ⊗ₜ[Poly V] z) := by
  rw [projectRaw,Graph.balance_tmul]

theorem projectRaw_smul (q : Poly W) (u : Pol ι ⊗[ℂ] F.levels.Gr) :
    Z.projectRaw F ((algebraMap (Poly W) (Pol ι) q) • u) = q • Z.projectRaw F u := by
  induction u using TensorProduct.inductionOn with
  | tmul p z =>
    rw [TensorProduct.smul_tmul',Z.projectRaw_tmul,Z.projectRaw_tmul,← map_smul,
      TensorProduct.smul_tmul',Algebra.smul_def q]
    rfl
  | add _ _ h k => rw [smul_add,Z.projectRaw_add,h,k,Z.projectRaw_add,smul_add]

end Model

end BMSZ.AC
