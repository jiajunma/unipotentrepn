import CombUnipotent.AC.ReesFibre
import CombUnipotent.AC.ReesPreimage
import CombUnipotent.AC.ReesStable

/-! # Specialize along an axis and remove torsion in the remaining parameter
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (s t : End R M) (h : Commute s t)

/-- Action of the remaining parameter on the first fibre. -/
def onAxis : End R (M ⧸ t.range) :=
  t.range.mapQ t.range s (fun {_} hx ↦ range_stable s t h _ hx)

/-- The map to the special fibre of the torsion-free lattice on this axis. -/
def specialize : M →ₗ[R] (((M ⧸ t.range) ⧸ torsion (onAxis s t h)) ⧸
    (clean (onAxis s t h)).range) :=
  (reduce (onAxis s t h)).comp t.range.mkQ

theorem specialize_surjective : Function.Surjective (specialize s t h) :=
  (reduce_surjective (onAxis s t h)).comp t.range.mkQ_surjective

theorem specialize_zero (x : M) :
    specialize s t h x = 0 ↔ x ∈ denominator s t := by
  change reduce (onAxis s t h) (t.range.mkQ x) = 0 ↔ _
  rw [reduce_zero, denominator, Submodule.mem_sup]
  have hmem (y : M) : t.range.mkQ (x - s y) ∈ torsion (onAxis s t h) ↔
      x - s y ∈ saturation s t.range :=
    quotient_torsion s _ (fun {_} hx ↦ range_stable s t h _ hx) _
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := t.range.mkQ_surjective z
    refine ⟨s y, ⟨y, rfl⟩, x - s y, (hmem y).mp ?_, by abel⟩
    rw [map_sub]
    exact hz
  · rintro ⟨u, ⟨y, rfl⟩, z, hz, he⟩
    refine ⟨t.range.mkQ y, ?_⟩
    have hm := (hmem y).mpr (by rw [← he, add_sub_cancel_left]; exact hz)
    rw [map_sub] at hm
    exact hm

end BMSZ.AC.Rees
