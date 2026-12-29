import CombUnipotent.Orbit.Eigenflag.TopFlags

/-! # Complex flags on the open-intersection orbit of (9.33) -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

open Isotropic

variable {N : Module.End ℂ (middle C P)}

/-- Start with the open-intersection definition (9.33) and
recover the shape of the induced matrix. The flags are counted
on the full complex isometry orbit, before the Cartan condition. -/
theorem flags_over_induced (hP : Isotropic C P)
    (he : C.ε = if o then 1 else -1)
    (hn : N ∈ hP.adapted.space.g) (hc : HasColumns N xs)
    (hd : finrank ℂ P = k) (hk : 0 < k) (h₂ : second xs ≤ k)
    (h : ContainsOpen C T (hP.fullSet 0 N)) :
    {Q | admissible C T xs k Q}.ncard = (if exceptional o k xs then 2 else 1) ∧
    ∀ Q, admissible C T xs k Q ↔ T ∈ locus C Q xs [k] := by
  obtain ⟨ht,hs⟩ := (hP.eq_9_33 he hn hc hd hk h₂).mp h
  have hp := hc.partition hn (o := o) he
  refine ⟨top_flag_count hp hk h₂ he ht hs,fun Q ↦ ?_⟩
  rw [top_middle hp hk h₂ ht hs]
  exact ⟨fun hq ↦ ⟨ht,hq⟩,fun hq ↦ hq.2⟩

end BMSZ.Orbit.Eigenflag
