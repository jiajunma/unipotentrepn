import CombUnipotent.Howe.FullFunctional
import CombUnipotent.Howe.FullOpen

/-!
# The annihilator of a source kernel

A continuous functional out of a full lift descends along the lifted
quotient exactly when it kills the pure tensors from the source kernel.
Invariance on the new tensor follows from surjectivity of the tensor map.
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

theorem fullClass_invariant (π : A.G →* (E →L[ℂ] E)) (g : A.G)
    (z : CompletedTensor E (Model P.dim)) :
    (differences P.ω π).mkQ (P.diagonalSource π g z) = (differences P.ω π).mkQ z := by
  rw [← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g,z,rfl⟩))

variable (L : LiftSpace P.ω π →L[ℂ] ℂ)
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [ContinuousConstSMul ℂ F]
  (hs : Function.Surjective f) (ho : IsOpenMap f)

include hs ho

theorem fullMap_descend (hk : ∀ x, f x = 0 → ∀ u,
    L ((differences P.ω π).mkQ (pureTensor x u)) = 0) :
    ∃ K : LiftSpace P.ω σ →L[ℂ] ℂ, ∀ z, K (P.fullMap f hf z) = L z := by
  let N := differences P.ω π
  let M := differences P.ω σ
  obtain ⟨T,hT⟩ := CompletedTensor.descend_left f (L.comp N.mkQL) hs hk ho
  have h (z) : T (P.tensorMap f z) = L (N.mkQ z) := hT z
  have ht : M ≤ T.toLinearMap.ker := by
    refine StarExact.relations_le_ker (P.diagonalSource σ) _ T.isClosed_ker ?_
    intro g v
    obtain ⟨z,rfl⟩ := (P.tensorMap_open f hs ho).2 v
    change T (P.diagonalSource σ g (P.tensorMap f z)) = T (P.tensorMap f z)
    rw [← P.tensorMap_source f hf,h,h,show N.mkQ (P.diagonalSource π g z) = N.mkQ z from
      P.fullClass_invariant π g z]
  refine ⟨M.liftQL T ht,fun z ↦ ?_⟩
  obtain ⟨w,rfl⟩ := N.mkQ_surjective z
  exact h w

theorem fullMap_descend_iff :
    (∃ K : LiftSpace P.ω σ →L[ℂ] ℂ, ∀ z, K (P.fullMap f hf z) = L z) ↔
    ∀ x, f x = 0 → ∀ u, L ((differences P.ω π).mkQ (pureTensor x u)) = 0 := by
  refine ⟨?_,P.fullMap_descend f hf L hs ho⟩
  rintro ⟨K,hK⟩ x hx u
  rw [← hK,fullMap_pure,hx]
  change K ((differences P.ω σ).mkQ (CompletedTensor.pure 0 u)) = 0
  rw [map_zero,LinearMap.zero_apply,map_zero,map_zero]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
