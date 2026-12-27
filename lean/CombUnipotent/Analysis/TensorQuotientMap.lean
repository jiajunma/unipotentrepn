import CombUnipotent.Analysis.TensorQuotientSpace

/-!
# Completed projective tensors of open surjections

The only countability assumptions are on the two source spaces.
For the density statement even the factor maps need only have dense range.
-/

noncomputable section
namespace BMSZ.Analysis
open TensorQuotient

variable {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
  [IsTopologicalAddGroup U] [IsTopologicalAddGroup V]
  (A : E →L[ℂ] U) (B : F →L[ℂ] V)

/-- Pure tensors with factors from dense ranges span a dense subspace. -/
theorem CompletedTensor.map_denseRange_of_denseRange (hA : DenseRange A) (hB : DenseRange B) :
    DenseRange (map A B) := by
  let R := (map A B).range
  intro z
  refine induct (P := fun x ↦ x ∈ R.topologicalClosure) z R.isClosed_topologicalClosure ?_
    (fun x y hx hy ↦ R.topologicalClosure.add_mem hx hy)
  intro u v
  refine (hA.prodMap hB).induction_on
    (p := fun z ↦ pureTensor z.1 z.2 ∈ R.topologicalClosure) (u,v)
    (R.isClosed_topologicalClosure.preimage continuous_pureTensor) ?_
  intro a
  exact R.le_topologicalClosure ⟨pureTensor a.1 a.2,map_pure A B a.1 a.2⟩

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ F]
  [ContinuousConstSMul ℂ U] [ContinuousConstSMul ℂ V]

theorem Projective.op_open (hA : Function.Surjective A) (hB : Function.Surjective B)
    (hoA : IsOpenMap A) (hoB : IsOpenMap B) : IsOpenMap (op A B) := by
  apply open_of_basis (op A B) (op_surjective A B hA hB)
    (hasBasis_gauge index_basis index_basis (fun i ↦ i.prop) (fun j ↦ j.prop))
  rintro ⟨i,j⟩
  rw [push_gauge A B hA hB]
  exact continuous_projective (continuous_push A hA hoA i.prop) (continuous_push B hB hoB j.prop)

/-- In particular, the assertion applies to Fréchet factors, and covers
quotients by the closed radicals of continuous pairings. -/
theorem CompletedTensor.map_open_surjective
    [FirstCountableTopology E] [FirstCountableTopology F]
    (hA : Function.Surjective A) (hB : Function.Surjective B)
    (hoA : IsOpenMap A) (hoB : IsOpenMap B) :
    IsOpenMap (map A B) ∧ Function.Surjective (map A B) := by
  have : FirstCountableTopology (Projective E F) := Projective.first_countable
  exact completion_open_surjective (Projective.op A B) (Projective.op_surjective A B hA hB)
    (Projective.op_open A B hA hB hoA hoB)

end BMSZ.Analysis
