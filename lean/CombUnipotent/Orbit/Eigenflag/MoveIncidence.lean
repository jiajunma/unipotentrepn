import CombUnipotent.Orbit.Eigenflag.FixedPlaneIncidence
import CombUnipotent.Orbit.Eigenflag.MovingIncidence

/-! # Full isometry saturation of the fixed-plane locus -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {a : ℂ}

/-- Use the full isometry group to move the flag back to one
chosen plane. This works on both components in the even orthogonal
case and at every value of the parameter. -/
theorem move_incidence (hp : C.Null P) (hd : finrank ℂ P = k) :
    (∃ Q, incidence C xs k T a Q) ↔
      ∃ f ∈ C.isometryGroup, incidence C xs k (f.conj T) a P := by
  constructor
  · rintro ⟨Q,hq⟩
    obtain ⟨f,hf,he⟩ := hq.2.1.conjugate hp (hq.2.2.1.trans hd.symm)
    exact ⟨f,hf,he ▸ hq.transport (f := f) hf⟩
  · rintro ⟨f,hf,h⟩
    have ht := h.transport (f := f.symm) (C.isometryGroup.inv_mem hf)
    have he : f.symm.conj (f.conj T) = T := by
      ext x
      change f.symm (f (T (f.symm (f x)))) = T x
      rw [f.symm_apply_apply,f.symm_apply_apply]
    rw [he] at ht
    exact ⟨_,ht⟩

/-- The rank locus in a fixed middle plus the strict nilradical
describes the entire projected incidence up to conjugation. -/
theorem saturated_incidence (hp : Isotropic C P) (hd : finrank ℂ P = k) :
    (∃ Q, incidence C xs k T a Q) ↔ ∃ f ∈ C.isometryGroup,
      ∃ N : Module.End ℂ (Isotropic.middle C P), N ∈ hp.adapted.space.g ∧
        (∀ i, powerRank N i ≤ ranks xs i) ∧
        ∃ X ∈ strict C P, f.conj T = hp.diagonal (a • 1) N + X := by
  rw [move_incidence hp.null hd]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ fixed_plane_incidence hp hd

end BMSZ.Orbit.Eigenflag
