import CombUnipotent.Theory.SiegelRegularProjection

/-! # Irreducibility of the two-sided span -/

noncomputable section

namespace BMSZ.Theory.SiegelRegular
open Module
open scoped Classical

variable {H : Type} [Group H]
  {U V W : Submodule ℂ (H → ℂ)}

namespace Simple
variable (u : Simple U) (w : Stable W)
include u

include w in
theorem copy (s : Finset H) (h : ¬Disjoint W (⨆ g ∈ s, U.map (right g))) :
    Nonempty (Copy U W) := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert g s hg ih =>
    let V := ⨆ k ∈ s, U.map (right k)
    by_cases hd : Disjoint W V
    · have he : (⨆ k ∈ insert g s, U.map (right k)) = U.map (right g) ⊔ V := by
        simpa only [V,Finset.sup_eq_iSup] using
          (Finset.sup_insert (s := s) (b := g) (f := fun k ↦ U.map (right k)))
      rw [he,Submodule.disjoint_def] at h
      push Not at h
      obtain ⟨z,hz,hm,ne⟩ := h
      obtain ⟨_,⟨a,ha,rfl⟩,v,hv,eq⟩ := Submodule.mem_sup.mp hm
      have hm : Summand g U V W := by
        refine ⟨hd,a,ha,z,hz,ne,?_⟩
        rw [← eq,sub_add_cancel_left]
        exact V.neg_mem hv
      exact hm.copy u (u.stable.subsum s) w
    exact ih hd

theorem full : Full (orbit U) where
  finite := u.stable.finite u.finite
  stable := u.stable.both
  nonzero := fun e ↦ u.nonzero (le_bot_iff.mp ((within U).trans e.le))
  simple := by
    intro W hw h ne
    obtain ⟨v,hv,hz⟩ := W.ne_bot_iff.mp ne
    obtain ⟨s,hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp (show
      v ∈ ⨆ k : H, U.map (right k) from hw hv)
    obtain ⟨e⟩ := u.copy h.1 s (fun d ↦ hz (Submodule.disjoint_def.mp d _ hv hs))
    exact e.coefficients u h

theorem identifies (k : Full V) (e : Copy U V) : V = orbit U := by
  have h := e.coefficients u k.stable
  exact le_antisymm (k.simple _ h u.full.stable u.full.nonzero) h

end Simple

end BMSZ.Theory.SiegelRegular
