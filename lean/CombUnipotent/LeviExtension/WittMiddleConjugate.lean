import CombUnipotent.LeviExtension.EffectiveOrbit
import CombUnipotent.LeviExtension.WittMiddleBlocks

/-! # Conjugation commutes with middle lifting -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

open Analysis.SectionTen.Moment
open scoped TensorProduct
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Conjugation commutes with middle lifting. -/
theorem witt_middle_conjugate (g : V ≃ₗ[ℂ] V) (hg : g ∈ Q.complexK)
    (he : E.map g.toLinearMap = E)
    (r : middle Q E ≃ₗ[ℂ] middle Q E)
    (hr : ∀ x : middle Q E, (r x : V) = g x)
    (y : End ℂ (middle Q E)) :
    g.conj (middleLift hE y) = middleLift hE (r.conj y) := by
  obtain ⟨hl, hi, ho, hoi, hm, hmi⟩ := witt_middle_blocks g hg he
  have hleft : ∀ x : V, x ∈ E →
      (g.conj (middleLift hE y)) x =
        middleLift hE (r.conj y) x := by
    intro x hx
    calc
      (g.conj (middleLift hE y)) x =
          g (middleLift hE y (g.symm x)) := rfl
      _ = g 0 := by rw [middle_left hE y (hi x hx)]
      _ = 0 := by simp
      _ = middleLift hE (r.conj y) x :=
        (middle_left hE (r.conj y) hx).symm
  have hright : ∀ x : V, x ∈ opposite Q E →
      (g.conj (middleLift hE y)) x =
        middleLift hE (r.conj y) x := by
    intro x hx
    calc
      (g.conj (middleLift hE y)) x =
          g (middleLift hE y (g.symm x)) := rfl
      _ = g 0 := by rw [middle_right hE y (hoi x hx)]
      _ = 0 := by simp
      _ = middleLift hE (r.conj y) x :=
        (middle_right hE (r.conj y) hx).symm
  have hmid : ∀ z : middle Q E,
      (g.conj (middleLift hE y)) (z : V) =
        middleLift hE (r.conj y) (z : V) := by
    intro z
    let t : middle Q E := r.symm z
    have rt : r t = z := r.apply_symm_apply z
    have hgt : g (t : V) = (z : V) := by
      have h := hr t
      rw [rt] at h
      exact h.symm
    have hginv : g.symm (z : V) = (t : V) := by
      calc
        g.symm (z : V) = g.symm (g (t : V)) := by rw [hgt]
        _ = (t : V) := g.symm_apply_apply (t : V)
    have hry : (r.conj y) z = r (y t) := by
      change r (y (r.symm z)) = r (y t)
      rfl
    have hA_z :
        (g.conj (middleLift hE y)) (z : V) =
          g ((y t : middle Q E) : V) := by
      calc
        (g.conj (middleLift hE y)) (z : V) =
            g (middleLift hE y (g.symm (z : V))) := rfl
        _ = g (middleLift hE y (t : V)) := by rw [hginv]
        _ = g ((y t : middle Q E) : V) := by
          rw [middle_apply hE y t]
    have hB_z :
        middleLift hE (r.conj y) (z : V) =
          g ((y t : middle Q E) : V) := by
      calc
        middleLift hE (r.conj y) (z : V) =
            (((r.conj y) z : middle Q E) : V) :=
          middle_apply hE (r.conj y) z
        _ = ((r (y t) : middle Q E) : V) := by rw [hry]
        _ = g ((y t : middle Q E) : V) := hr (y t)
    exact hA_z.trans hB_z.symm
  apply LinearMap.ext
  intro x
  obtain ⟨⟨u, v, w⟩, rfl⟩ := hE.coordinates.surjective x
  simp only [coordinates_apply, map_add]
  rw [hleft (u : V) u.prop, hmid v, hright (w : V) w.prop]

end BMSZ.Theory.LeviExtension.CompactBase
