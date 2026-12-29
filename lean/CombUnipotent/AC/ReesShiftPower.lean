import CombUnipotent.AC.ReesStabilization
import CombUnipotent.AC.ReesMembership

/-! # A single shift embeds a Noetherian lattice in a commensurable one
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (f : End A M) (I J : Submodule A M)
    (hi : ∀ x ∈ I, f x ∈ I) (hj : ∀ x ∈ J, f x ∈ J)

include hj in
theorem uniform_shift [IsNoetherian A I] (h : I ≤ saturation f J) :
    ∃ n : ℕ, ∀ x ∈ I, (f ^ n) x ∈ J := by
  let c : ℕ →o Submodule A I :=
    ⟨fun n ↦ (J.comap (f^n)).comap I.subtype,
      fun _ _ h ↦ Submodule.comap_mono (preimages_mono f J hj h)⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A I) c
  refine ⟨n,fun x hx ↦ ?_⟩
  obtain ⟨m,hm⟩ := (saturation_mem f J hj x).mp (h hx)
  have le : c m ≤ c n := by
    rcases le_total m n with e|e
    · exact c.monotone e
    · exact (hn _ e).ge
  exact le (show (⟨x,hx⟩ : I) ∈ c m from hm)

include hi in
theorem restricted_power (n : ℕ) (x : I) :
    ((f.restrict (p := I) hi ^ n) x : I).val = (f ^ n) x.val := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    exact congrArg f ih

end BMSZ.AC.Rees
