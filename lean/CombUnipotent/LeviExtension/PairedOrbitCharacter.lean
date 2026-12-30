import CombUnipotent.LeviExtension.PairedProjectionExtend
import CombUnipotent.LeviExtension.PairedOrbitEntry
import CombUnipotent.LeviExtension.PairedCoordinates
import CombUnipotent.LeviExtension.EffectiveOrbit
import CombUnipotent.LeviExtension.BaseInvariant

/-! # Extend the generator pair relations to the orbit algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
variable {G S Ω V : Type} [Group G] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q) (a : End ℂ V)

/-- Extend the generator pair relations to the orbit algebra. -/
theorem paired_orbit_character
    (D : Subalgebra ℂ ((G → S) × Ω))
    (h0 : ∀ z : Ω, ((0 : G → S), z) ∈ D → z = 0)
    (x : Ω ⊗[ℂ] End ℂ V)
    (h : pairedCoordinates D (fun g ↦ (1 : S) ⊗ₜ[ℂ] (s.rep g).conj a) x) :
    ∃ e : orbitAlgebra s a →ₐ[ℂ] Ω,
      ∀ (f : orbitAlgebra s a) (z : Ω),
        (promote G S f.val, z) ∈ D ↔ e f = z := by
  have hb : ∀ i : V × V, ∃ z : Ω, (promote G S (entry s a i), z) ∈ D := by
    intro i
    exact paired_orbit_entry (s := s) (a := a) (D := D) (x := x) (h := h) (i := i)
  exact paired_projection_extend (D := D) (h0 := h0) (j := promote G S)
    (b := entry s a) (hb := hb)

end BMSZ.Theory.LeviExtension.Effective
