import CombUnipotent.AC.SymbolProject
import CombUnipotent.AC.CompactSymbol

/-! # Images of compact and graph relations in commutative theta -/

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

def projectKernel (Z : Model s t α β b) : Submodule ℂ (Pol ι ⊗[ℂ] F.levels.Gr) where
  carrier := {u | Z.projectRaw F u = 0}
  zero_mem' := Z.projectRaw_zero F
  add_mem' {u v} hu hv := (Z.projectRaw_add F u v).trans (by rw [hu,hv,zero_add])
  smul_mem' c u hu := by
    change Z.projectRaw F u = 0 at hu
    change Z.projectRaw F (c • u) = 0
    rw [← IsScalarTower.algebraMap_smul (Pol ι),IsScalarTower.algebraMap_apply ℂ (Poly W) (Pol ι),
      Z.projectRaw_smul,hu,smul_zero]

theorem projectRaw_compact (g : G) (u : Pol ι ⊗[ℂ] F.levels.Gr) :
    Z.projectRaw F (Z.gradedCompact F hv hs g u) = Z.projectRaw F u := by
  induction u using TensorProduct.inductionOn with
  | tmul p z =>
    rw [Z.gradedCompact_pair,Z.projectRaw_tmul,Z.projectRaw_tmul]
    exact diagonal_eq _ _ _ _ _ _ _
  | add _ _ h k => rw [map_add,Z.projectRaw_add,h,k,Z.projectRaw_add]

theorem projectRaw_graph (i : δ) (u : Pol ι ⊗[ℂ] F.levels.Gr) :
    Z.projectRaw F (d.graph F.levels.Gr i u) = 0 := by
  induction u using TensorProduct.inductionOn with
  | tmul p z =>
    rw [d.graph_tmul,Z.projectRaw_sub,Z.projectRaw_tmul,Z.projectRaw_tmul,
      TensorProduct.smul_tmul,sub_self]
  | add _ _ h k => rw [map_add,Z.projectRaw_add,h,k,zero_add]

theorem symbol_relations :
    Relative.relations (Z.gradedCompact F hv hs) (d.graph F.levels.Gr) ≤ Z.projectKernel F := by
  refine Relative.relations_le (fun g u ↦ ?_) (fun i u ↦ Z.projectRaw_graph d F i u)
  change Z.projectRaw F (_ - _) = 0
  rw [Z.projectRaw_sub,Z.projectRaw_compact,sub_self]

end Model

end BMSZ.AC
