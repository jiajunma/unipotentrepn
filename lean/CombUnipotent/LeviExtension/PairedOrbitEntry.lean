import CombUnipotent.LeviExtension.PairedCoordinates
import CombUnipotent.LeviExtension.EffectiveOrbit
import CombUnipotent.LeviExtension.BaseOrbit

/-! # One paired coordinate yields a promoted orbit coefficient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
variable {G S Ω V : Type} [Group G] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q) (a : End ℂ V)

/-- One paired coordinate yields a promoted orbit coefficient. -/
theorem paired_orbit_entry (D : Subalgebra ℂ ((G → S) × Ω)) (x : Ω ⊗[ℂ] End ℂ V) (h : pairedCoordinates D (fun g ↦ (1 : S) ⊗ₜ[ℂ] (s.rep g).conj a) x) (i : V × V) : ∃ z : Ω, (promote G S (entry s a i), z) ∈ D := by
  let l : Dual ℂ (End ℂ V) :=
    (Q.B.flip i.2).comp (LinearMap.applyₗ i.1)
  have heq :
      (fun g ↦ read l ((1 : S) ⊗ₜ[ℂ] (s.rep g).conj a)) =
        promote G S (entry s a i) := by
    funext g
    have hlT :
        l ((s.rep g).conj a) =
          Q.B ((s.rep g).conj a i.1) i.2 := by
      simp [l]
    calc
      read l ((1 : S) ⊗ₜ[ℂ] (s.rep g).conj a) =
          algebraMap ℂ S (l ((s.rep g).conj a)) := by
        rw [read_pure, Algebra.smul_def, mul_one]
      _ = algebraMap ℂ S (Q.B ((s.rep g).conj a i.1) i.2) := by
        rw [hlT]
      _ = algebraMap ℂ S (entry s a i g) := by
        rw [entry_conj s a i g]
      _ = promote G S (entry s a i) g := by
        rfl
  refine ⟨read l x, ?_⟩
  have hl := h l
  change
    (fun g ↦ read l ((1 : S) ⊗ₜ[ℂ] (s.rep g).conj a), read l x) ∈ D at hl
  rw [heq] at hl
  exact hl

end BMSZ.Theory.LeviExtension.Effective
