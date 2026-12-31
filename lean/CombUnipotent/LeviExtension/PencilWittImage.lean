import CombUnipotent.Orbit.OrthogonalFamily

/-! # Construct a preimage pointwise using the inverse linear equivalences -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {ι : Type} {U W V : ι → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (F : ∀ i, ((U i × U i) × W i) ≃ₗ[ℂ] V i)

/-- Construct a preimage pointwise using the inverse linear equivalences. -/
theorem pencil_witt_image {ι : Type} {U W V : ι → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (F : ∀ i, ((U i × U i) × W i) ≃ₗ[ℂ] V i) : Function.Surjective (fun x : (((∀ i, U i) × (∀ i, U i)) × (∀ i, W i)) => fun i => F i ((x.1.1 i, x.1.2 i), x.2 i)) := by
  intro v
  refine ⟨((fun i => ((F i).symm (v i)).1.1, fun i => ((F i).symm (v i)).1.2), fun i => ((F i).symm (v i)).2), ?_⟩
  funext i
  change F i ((F i).symm (v i)) = v i
  exact (F i).apply_symm_apply (v i)

end BMSZ.Theory.LeviExtension.Effective
