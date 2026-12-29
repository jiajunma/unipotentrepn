import CombUnipotent.AC.WeightedCompact
import CombUnipotent.AC.LiftProducts
import CombUnipotent.Howe.FullAscending

/-! # The target coordinates commute with both source actions -/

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

namespace Model

def weightedTarget (v : Coordinate W) : Operator (Z.weighted F) 1 :=
  rising (Z.tensor_exhaustive F.levels F.good.exhaustive) 0
    (raises_act (Z.tensorRaising F.levels).layers v)

theorem weightedTarget_tmul (v : Coordinate W) (p : Pol ι) (x : X) :
    (Z.weightedTarget F v).op (p ⊗ₜ[ℂ] x) = Z.omegaLeft (HC.direction P v) p ⊗ₜ[ℂ] x := rfl

theorem target_compact (v : Coordinate W) (g : G) (x : Pol ι ⊗[ℂ] X) :
    (Z.weightedTarget F v).op ((Z.weightedCompact F hv hs g).op x) =
      (Z.weightedCompact F hv hs g).op ((Z.weightedTarget F v).op x) := by
  change (Z.weightedTarget F v).op ((Z.relative M hv hs).coeff g x) = (Z.relative M hv hs).coeff g _
  induction x using TensorProduct.inductionOn with
  | tmul p x =>
    rw [Z.relative_compact,Z.weightedTarget_tmul,Z.weightedTarget_tmul,Z.relative_compact]
    exact congrArg (fun y ↦ y ⊗ₜ[ℂ] M.K g x) (DFunLike.congr_fun
      (Z.actions.left Z.oscillator Z.chart.dual Z.onto g (HC.direction P v).val).eq.symm p)
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]

theorem target_trace (v : Coordinate W) (i : δ) (x : Pol ι ⊗[ℂ] X) :
    (Z.weightedTarget F v).op ((Z.weightedTrace d F i).op x) =
      (Z.weightedTrace d F i).op ((Z.weightedTarget F v).op x) := by
  change (Z.weightedTarget F v).op (Z.tensorSource F.levels (d.linear i) x) = Z.tensorSource F.levels (d.linear i) _
  induction x using TensorProduct.inductionOn with
  | tmul p x =>
    rw [Z.tensorSource_apply F.levels M F.agrees,map_add,Z.weightedTarget_tmul,
      Z.weightedTarget_tmul,Z.weightedTarget_tmul,Z.tensorSource_apply F.levels M F.agrees]
    refine congrArg (fun y ↦ y ⊗ₜ[ℂ] x + _) ?_
    exact DFunLike.congr_fun (Z.oscillator.derived_commute Z.chart.dual Z.onto
      (Y := (HC.direction Q (d.linear i)).val) (HC.direction P v).prop).eq p
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]

end Model

end BMSZ.AC
