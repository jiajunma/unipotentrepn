import CombUnipotent.Howe.CompactSourceSplit
import CombUnipotent.Howe.ClosedImages
import CombUnipotent.Analysis.TensorQuotientMap
import CombUnipotent.Analysis.StarExactDouble

/-!
# The full lift of a continuous intertwiner

On the tensor product the operator is the given map on the source
factor and the identity on the oscillator. Morphisms of full lifts
are taken on the actual separated quotients.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Symplectic Heisenberg QuotientDual
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (F →L[ℂ] F)}
  (f : E →L[ℂ] F) (hf : ∀ g x, f (π g x) = σ g (f x))

def tensorMap := CompletedTensor.map f (ContinuousLinearMap.id ℂ (Model P.dim))

omit [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] in
theorem tensorMap_pure (x : E) (u : Model P.dim) :
    P.tensorMap f (pureTensor x u) = pureTensor (f x) u :=
  CompletedTensor.map_pure _ _ _ _

omit [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] in
theorem tensorMap_target (t : S.G) (z : CompletedTensor E (Model P.dim)) :
    P.tensorMap f ((Symplectic.target P.ω).onTensor E t z) =
    (Symplectic.target P.ω).onTensor F t (P.tensorMap f z) := by
  suffices (P.tensorMap f).comp ((Symplectic.target P.ω).onTensor E t) =
      ((Symplectic.target P.ω).onTensor F t).comp (P.tensorMap f) from DFunLike.congr_fun this z
  apply CompletedTensor.ext
  intro x u
  simp only [ContinuousLinearMap.comp_apply,Positive.Target.onTensor_pure,tensorMap_pure]

include hf in
theorem tensorMap_source (g : A.G) (z : CompletedTensor E (Model P.dim)) :
    P.tensorMap f (P.diagonalSource π g z) = P.diagonalSource σ g (P.tensorMap f z) := by
  suffices (P.tensorMap f).comp (P.diagonalSource π g) =
      (P.diagonalSource σ g).comp (P.tensorMap f) from DFunLike.congr_fun this z
  apply CompletedTensor.ext
  intro x u
  simp only [ContinuousLinearMap.comp_apply,diagonal_pure,tensorMap_pure,hf]

include hf in
theorem tensorMap_differences :
    differences P.ω π ≤ (differences P.ω σ).comap (P.tensorMap f).toLinearMap :=
  StarExact.map_relations (a := P.diagonalSource π) (b := P.diagonalSource σ)
    _ (P.tensorMap_source f hf)

def fullMap : LiftSpace P.ω π →L[ℂ] LiftSpace P.ω σ :=
  (differences P.ω π).liftQL ((differences P.ω σ).mkQL.comp (P.tensorMap f))
    (fun _ hz ↦ (Submodule.Quotient.mk_eq_zero _).mpr (P.tensorMap_differences f hf hz))

theorem fullMap_class (z : CompletedTensor E (Model P.dim)) :
    P.fullMap f hf ((differences P.ω π).mkQ z) =
      (differences P.ω σ).mkQ (P.tensorMap f z) := rfl

theorem fullMap_pure (x : E) (u : Model P.dim) :
    P.fullMap f hf ((differences P.ω π).mkQ (pureTensor x u)) =
      (differences P.ω σ).mkQ (pureTensor (f x) u) := by rw [fullMap_class,tensorMap_pure]

theorem fullMap_equivariant (t : S.G) (z : LiftSpace P.ω π) :
    P.fullMap f hf (full P.ω π t z) = full P.ω σ t (P.fullMap f hf z) := by
  obtain ⟨w,rfl⟩ := (differences P.ω π).mkQ_surjective z
  exact congrArg (differences P.ω σ).mkQ (P.tensorMap_target f t w)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
