import CombUnipotent.Howe.DualSlices
import CombUnipotent.Howe.JointExpansion
import CombUnipotent.Howe.DenseSlices
import CombUnipotent.Analysis.StarGenerationAlgebraic

/-!
# Tensor representatives on a dense linear subspace of the oscillator

The subspace consists of all vectors finite under the compact source.
Every creation grade lies in this subspace. The representative of the
joint map on such a vector is the finite sum obtained by interpolation.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual StarExact.Decay BMSZ.Howe
open Theory.GoodIntegral.OscillatorChoice.Rallis.Ladder

attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {Y : Action S.G} {J : Pairing X.V U.V}
  (a : Contragredient P.source (operators X) (operators U) J)
  (b : P.howePair.Joint U Y) (hy : CasselmanWallach P.target (operators Y))

theorem dense_source_finite (P : SchrödingerPair S A) :
    Dense (finiteSpace A.native.K.subtype P.sourceOperators : Set (Model P.dim)) := by
  have h : algebraic P.dim ≤ finiteSpace A.native.K.subtype P.sourceOperators := by
    apply iSup_le
    intro d w hw
    change FiniteOrbit A.native.K.subtype P.sourceOperators w
    apply Submodule.finiteDimensional_of_le (S₂ := grade P.dim d)
    exact Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact P.gradeSource d k w hw)
  exact (dense P.dim).mono h

theorem dualSlice_sum (u : U.V) {n : ℕ} (y : Fin n → Y.V) (x : Fin n → X.V) :
    dualSlice (P := P) a hy u (∑ i, pureTensor (y i) (x i)) = ∑ i, J (x i) u • y i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ dualSlice_pure (P := P) a hy u (y i) (x i)

theorem joint_representative (w : Model P.dim)
    (hw : w ∈ finiteSpace A.native.K.subtype P.sourceOperators) :
    ∃ z, ∀ u, dualSlice (P := P) a hy u z = b.B u w := by
  obtain ⟨n,x,y,h⟩ := joint_expansion a b hy w hw
  exact ⟨∑ i, pureTensor (y i) (x i),fun u ↦ (dualSlice_sum (P := P) a hy u y x).trans (h u).symm⟩

theorem joint_finite_tensor (w : Model P.dim)
    (hw : w ∈ finiteSpace A.native.K.subtype P.sourceOperators)
    (z : CompletedTensor Y.V X.V) (hz : ∀ u, dualSlice (P := P) a hy u z = b.B u w) :
    ∃ (n : ℕ) (y : Fin n → Y.V) (x : Fin n → X.V),
      z = ∑ i, pureTensor (y i) (x i) ∧ ∀ u, b.B u w = ∑ i, J (x i) u • y i := by
  obtain ⟨n,x,y,h⟩ := joint_expansion a b hy w hw
  refine ⟨n,y,x,dualSlice_separates (P := P) a hy _ _ (fun u ↦ ?_),h⟩
  exact (hz u).trans ((h u).trans (dualSlice_sum (P := P) a hy u y x).symm)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
