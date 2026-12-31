import CombUnipotent.Orbit.OrthogonalFamily

/-! # Pointwise injectivity of the linear equivalences implies injectivity on triples -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {ι : Type} {U W V : ι → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (F : ∀ i, ((U i × U i) × W i) ≃ₗ[ℂ] V i)

/-- Pointwise injectivity of the linear equivalences implies injectivity on triples. -/
theorem pencil_witt_projection (F : ∀ i, ((U i × U i) × W i) ≃ₗ[ℂ] V i) :
    Function.Injective (fun x : (((∀ i, U i) × (∀ i, U i)) × (∀ i, W i)) =>
      fun i => F i ((x.1.1 i, x.1.2 i), x.2 i)) := by
  intro x y h
  have h₁ : x.1.1 = y.1.1 := by
    funext i
    exact congrArg (fun t => t.1.1)
      ((F i).injective (congrArg (fun g => g i) h))
  have h₂ : x.1.2 = y.1.2 := by
    funext i
    exact congrArg (fun t => t.1.2)
      ((F i).injective (congrArg (fun g => g i) h))
  have h₃ : x.2 = y.2 := by
    funext i
    exact congrArg (fun t => t.2)
      ((F i).injective (congrArg (fun g => g i) h))
  exact Prod.ext (Prod.ext h₁ h₂) h₃

end BMSZ.Theory.LeviExtension.Effective
