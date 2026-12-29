import CombUnipotent.Orbit.Eigenflag.GraphIncidence
import CombUnipotent.Orbit.LeviRadical

/-! # Residual ranks, Witt coordinates and nilradical translations -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {a : ℂ}

/-- The abstract residual rank equals the rank on the actual
nondegenerate middle in a Witt splitting, with no orbit restriction. -/
theorem middle_power_rank (hp : Isotropic C P) (ht : T ∈ C.g)
    (hi : ∀ x ∈ P, T x ∈ P) (i : ℕ) :
    powerRank (hp.mid ht hi) i = residualRank C T P i := by
  rw [residualRank,← quotient_rank hi (stable_perp ht hi)]
  apply Jordan.ranks_of_similar (f := hp.middleEquiv)
  intro x
  change _ = hp.middleEquiv (hp.middleEquiv.symm _)
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Adding an element of the nilradical keeps the entire
incidence, including the scalar and all middle inequalities. -/
theorem incidence.same_blocks (h : incidence C xs k T a P)
    {B : Module.End ℂ V} (hb : B ∈ fibre C P T) : incidence C xs k B a P := by
  have hi (x) (hx : x ∈ P) : T x ∈ P := (h.2.2.2.1 x hx).symm ▸ P.smul_mem a hx
  refine ⟨hb.1,h.2.1,h.2.2.1,fun x hx ↦ (hb.2.first x hx).trans (h.2.2.2.1 x hx),?_⟩
  intro i
  have hi' := hb.2.stable hi
  rw [residualRank,← quotient_rank hi' (stable_perp hb.1 hi'),hb.2.quotient h.1 hb.1 hi,
    quotient_rank]
  exact h.2.2.2.2 i

end BMSZ.Orbit.Eigenflag
