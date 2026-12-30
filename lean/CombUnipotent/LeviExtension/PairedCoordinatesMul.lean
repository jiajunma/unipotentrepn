import CombUnipotent.LeviExtension.PairedCoordinates

/-! # Paired coordinates are preserved by ordered products in a finite dimensional algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [Ring X] [Algebra ℂ X] [FiniteDimensional ℂ X]
    {B : Subalgebra ℂ ((G → S) × Ω)}
    {u v : G → S ⊗[ℂ] X} {u₀ v₀ : Ω ⊗[ℂ] X}

/-- Paired coordinates are preserved by ordered products in a finite dimensional algebra. -/
theorem paired_coordinates_mul (hu : pairedCoordinates B u u₀)
    (hv : pairedCoordinates B v v₀) :
    pairedCoordinates B (fun g ↦ u g * v g) (u₀ * v₀) := by
  classical
  intro l
  let b := Module.finBasis ℂ X
  let z := fun i ↦
    ((fun g ↦ read (b.coord i) (u g)), read (b.coord i) u₀) *
      ((fun g ↦ read (l.comp (LinearMap.mul ℂ X (b i))) (v g)),
        read (l.comp (LinearMap.mul ℂ X (b i))) v₀)
  have hz : ∀ i, z i ∈ B := by
    intro i
    exact B.mul_mem (hu (b.coord i))
      (hv (l.comp (LinearMap.mul ℂ X (b i))))
  change ((fun g ↦ read l (u g * v g)), read l (u₀ * v₀)) ∈ B
  have h_eq :
      ((fun g ↦ read l (u g * v g)), read l (u₀ * v₀)) = ∑ i, z i := by
    apply Prod.ext
    · funext g
      change read l (u g * v g) = _
      rw [read_product b l (u g) (v g)]
      simp [z, Prod.fst_sum, Finset.sum_apply]
    · change read l (u₀ * v₀) = _
      rw [read_product b l u₀ v₀]
      simp [z, Prod.snd_sum]
  rw [h_eq]
  exact Subalgebra.sum_mem B (fun i _ ↦ hz i)

end BMSZ.Theory.LeviExtension.Effective
