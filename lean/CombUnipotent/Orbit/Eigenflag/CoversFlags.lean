import CombUnipotent.Orbit.Eigenflag.BracketForm
import CombUnipotent.Orbit.Eigenflag.CommonBracket
import CombUnipotent.Orbit.Eigenflag.IncidenceImage

/-! # A hyperplane missing all flags above the chosen base point -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {L : Fin k → Dual ℂ V} {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}

/-- The chosen tests separate every plane over a given base point. -/
def covers_flags (C : ClassicalSpace V) (T : Module.End ℂ V) (xs : DualPart)
    (a : ℂ) (L : Fin k → Dual ℂ V) : Prop :=
  ∀ P, incidence C xs k T a P → separates_plane P L

theorem covers_flags_iff [Finite σ] :
    covers_flags C (T + (base_pair b x).1.val) xs (base_pair b x).2 L ↔
      ∀ z, (x,z) ∈ flag_cone T xs b d → z ≠ 0 →
        cone_eval x z (bracket_form τ d L) ≠ 0 := by
  constructor
  · intro hc z hz hn
    rw [bracket_form_eval]
    have hp := (map_ne_zero_iff d.symm d.symm.injective).mpr hn
    obtain ⟨P,hi,ht⟩ := Or.resolve_left hz hp
    exact (ht.nonzero_iff hp).mpr (hc P hi)
  · intro h P hi
    obtain ⟨p,hp,hn⟩ := plane_line_exists hi.2.2.1
    have hz : (x,d p) ∈ flag_cone T xs b d := by
      change flag_tensor C xs k _ _ (d.symm (d p))
      rw [d.symm_apply_apply]
      exact Or.inr ⟨P,hi,hp⟩
    have hf := h _ hz ((map_ne_zero_iff d d.injective).mpr hn)
    rw [bracket_form_eval,d.symm_apply_apply] at hf
    exact (hp.nonzero_iff hn).mp hf

theorem covers_top (hp : Partition o xs) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [k])) :
    ∃ L : Fin k → Dual ℂ V, covers_flags C T xs 0 L := by
  obtain ⟨L,hl⟩ := top_bracket hp h₂ he ht hc
  exact ⟨L,fun P h ↦ hl P ((incidence_zero ht).mp h)⟩

end BMSZ.Orbit.Eigenflag
