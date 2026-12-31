import CombUnipotent.LeviExtension.PencilWittEmbedding
import CombUnipotent.LeviExtension.PencilWittAction
import CombUnipotent.LeviExtension.PencilWittGrading
import CombUnipotent.Orbit.OrthogonalFamily

/-! # Assemble the local equivalences pointwise and prove both relations coordinatewise -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {ι : Type} {U W V : ι → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (F : ∀ i, ((U i × U i) × W i) ≃ₗ[ℂ] V i)

/-- Assemble the local equivalences pointwise and prove both relations coordinatewise. -/
theorem pencil_witt_sum
    (X S : ∀ i, End ℂ (V i))
    (D : ∀ i, End ℂ (U i))
    (R N : ∀ i, End ℂ (W i))
    (z : ℂ)
    (h : ∀ i, ∃ F : ((U i × U i) × W i) ≃ₗ[ℂ] V i,
      (∀ a b w, X i (F ((a, b), w)) = F ((z • a, (-z) • b), N i w)) ∧
        ∀ a b w, S i (F ((a, b), w)) = F ((D i b, D i a), R i w)) :
    ∃ f : (((∀ i, U i) × (∀ i, U i)) × (∀ i, W i)) ≃ₗ[ℂ] (∀ i, V i),
      (∀ (a b : ∀ i, U i) (w : ∀ i, W i),
          sumMap X (f ((a, b), w)) = f ((z • a, (-z) • b), sumMap N w)) ∧
        ∀ (a b : ∀ i, U i) (w : ∀ i, W i),
          sumMap S (f ((a, b), w)) =
            f ((sumMap D b, sumMap D a), sumMap R w) := by
  classical
  choose F hF using h
  have hX : ∀ i (a b : U i) (w : W i),
      X i (F i ((a, b), w)) = F i ((z • a, (-z) • b), N i w) :=
    fun i => (hF i).1
  have hS : ∀ i (a b : U i) (w : W i),
      S i (F i ((a, b), w)) = F i ((D i b, D i a), R i w) :=
    fun i => (hF i).2
  obtain ⟨f, hf⟩ := pencil_witt_embedding (F := F)
  refine ⟨f, ?_, ?_⟩
  · exact pencil_witt_action (F := F) f hf X N z hX
  · exact pencil_witt_grading (F := F) f hf S D R hS

end BMSZ.Theory.LeviExtension.Effective
