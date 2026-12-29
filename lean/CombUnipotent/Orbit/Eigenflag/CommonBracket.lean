import CombUnipotent.Orbit.Eigenflag.PlanePolynomial
import CombUnipotent.Orbit.Eigenflag.LinearModel
import CombUnipotent.Orbit.Eigenflag.TopFlags

/-! # A single Plücker coordinate nonzero at every top flag -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

/-- Finitely many planes of equal dimension admit the same
nonvanishing Plücker coordinate, in a suitable dual frame. -/
theorem common_bracket {S : Set (Submodule ℂ V)}
    (hs : S.Finite) (hd : ∀ P ∈ S, finrank ℂ P = k) :
    ∃ L : Fin k → Dual ℂ V, ∀ P ∈ S, separates_plane P L := by
  classical
  let e := (Module.finBasis ℂ (Fin k → Dual ℂ V)).equivFun
  let _ : Fintype S := hs.fintype
  choose q hq he using fun P : S ↦ plane_polynomial (hd _ P.prop) e
  by_contra hn
  apply (Finset.prod_ne_zero_iff.mpr fun i (_ : i ∈ Finset.univ) ↦ hq i)
  refine polynomial_ext e fun M ↦ ?_
  rw [map_prod,map_zero]
  by_contra h
  apply hn
  exact ⟨M,fun P hp ↦ (he ⟨P,hp⟩ M).mp
    (Finset.prod_ne_zero_iff.mp h ⟨P,hp⟩ (Finset.mem_univ _))⟩

/-- The zero-dimensional flag and both exceptional pairs are allowed. -/
theorem top_bracket (hp : Partition o xs) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [k])) :
    ∃ L : Fin k → Dual ℂ V, ∀ P, admissible C T xs k P → separates_plane P L := by
  apply common_bracket (S := {P | admissible C T xs k P}) _ (fun _ h ↦ h.2.1)
  by_cases hk : k = 0
  · exact (Set.finite_singleton (⊥ : Submodule ℂ V)).subset fun _ h ↦
      Submodule.finrank_eq_zero.mp (h.2.1.trans hk)
  have hk' := Nat.pos_of_ne_zero hk
  have hc' : HasColumns T (induce o k xs) :=
    fun j ↦ (hc j).trans (diagram_ranks (glInduce_zero hp hk' h₂) j)
  obtain ⟨P,Q,_,hf⟩ := top_flags hp hk' h₂ he ht hc'
  exact ((Set.finite_singleton Q).insert P).subset fun R h ↦ (hf R).mp h

end BMSZ.Orbit.Eigenflag
