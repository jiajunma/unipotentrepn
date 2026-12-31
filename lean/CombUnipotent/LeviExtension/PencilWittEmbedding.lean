import CombUnipotent.LeviExtension.PencilWittProjection
import CombUnipotent.LeviExtension.PencilWittImage
import CombUnipotent.Orbit.OrthogonalFamily

/-! # Construct the componentwise linear equivalence and verify its formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {ι : Type} {U W V : ι → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (F : ∀ i, ((U i × U i) × W i) ≃ₗ[ℂ] V i)

/-- Construct the componentwise linear equivalence and verify its formula. -/
theorem pencil_witt_embedding :
    ∃ f : (((∀ i, U i) × (∀ i, U i)) × (∀ i, W i)) ≃ₗ[ℂ] (∀ i, V i),
      ∀ (a b : ∀ i, U i) (w : ∀ i, W i) i, f ((a, b), w) i = F i ((a i, b i), w i) := by
  let G : (((∀ i, U i) × (∀ i, U i)) × (∀ i, W i)) →ₗ[ℂ] (∀ i, V i) :=
    { toFun := fun x i => F i ((x.1.1 i, x.1.2 i), x.2 i)
      map_add' := by
        intro x y
        funext i
        exact map_add (F i)
          ((x.1.1 i, x.1.2 i), x.2 i)
          ((y.1.1 i, y.1.2 i), y.2 i)
      map_smul' := by
        intro c x
        funext i
        exact map_smul (F i) c
          ((x.1.1 i, x.1.2 i), x.2 i) }
  have hG : Function.Bijective G :=
    ⟨pencil_witt_projection F, pencil_witt_image F⟩
  refine ⟨LinearEquiv.ofBijective G hG, ?_⟩
  intro a b w i
  rfl

end BMSZ.Theory.LeviExtension.Effective
