import CombUnipotent.Orbit.Eigenflag.MiddlePowerRank

/-! # The matrix incidence at a fixed plane is a Levi locus plus the nilradical -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {a : ℂ}

theorem diagonal_incidence (hp : Isotropic C P) (hd : finrank ℂ P = k)
    (a : ℂ) {N : Module.End ℂ (Isotropic.middle C P)} (hn : N ∈ hp.adapted.space.g)
    (hr : ∀ i, powerRank N i ≤ ranks xs i) :
    incidence C xs k (hp.diagonal (a • 1) N) a P := by
  let A : Module.End ℂ P := a • 1
  have ht := hp.diagonal_skew A hn
  refine ⟨ht,hp.null,hd,?_,?_⟩
  · intro x hx
    exact hp.diagonal_left A N ⟨x,hx⟩
  · intro i
    rw [← middle_power_rank hp ht (hp.diagonal_stable A N),hp.mid_diagonal A hn]
    exact hr i

/-- The fixed-plane incidence is the middle rank locus plus
the strict nilradical, translated by the scalar diagonal. -/
theorem fixed_plane_incidence (hp : Isotropic C P) (hd : finrank ℂ P = k) :
    incidence C xs k T a P ↔
      ∃ N : Module.End ℂ (Isotropic.middle C P), N ∈ hp.adapted.space.g ∧
         (∀ i, powerRank N i ≤ ranks xs i) ∧
        ∃ X ∈ strict C P, T = hp.diagonal (a • 1) N + X := by
  constructor
  · intro h
    have hi (x) (hx : x ∈ P) : T x ∈ P := (h.2.2.2.1 x hx).symm ▸ P.smul_mem a hx
    have he : T.restrict hi = a • (1 : Module.End ℂ P) := by
      ext x
      exact h.2.2.2.1 x x.prop
    refine ⟨_,hp.mid_skew h.1 hi,fun i ↦ ?_,?_⟩
    · rw [middle_power_rank]
      exact h.2.2.2.2 i
    · have hu := hp.diagonal_fibre h.1 hi
      rw [he,fibre_translate (hp.diagonal_skew _ (hp.mid_skew h.1 hi))] at hu
      exact hu
  · rintro ⟨N,hn,hr,h⟩
    apply (diagonal_incidence hp hd a hn hr).same_blocks
    rw [fibre_translate (hp.diagonal_skew _ hn)]
    exact h

end BMSZ.Orbit.Eigenflag
