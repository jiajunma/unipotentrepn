import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # Postcomposition with the inverse completion equivalence gives the required lift -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open AdicCompletion

variable {K A D : Type} [Field K] [CommRing A] [CommRing D]
    [Algebra K A] [Algebra K D] (I : Ideal A) (J : Ideal D)
    (f : A →ₐ[K] D)

/-- Postcomposition with the inverse completion equivalence gives the required lift. -/
theorem completed_path_lift [IsAdicComplete J D] (h : I.map f.toRingHom ≤ J) : ∃ r : AdicCompletion I A →+* D, ∀ a, r (of I A a) = f a := by
  have hex : ∃ u : AdicCompletion I A →+* AdicCompletion J D,
      realizes_residues I J f.toRingHom u := by
    apply realize_residues
    exact h
  obtain ⟨u, hu⟩ := hex
  refine ⟨(ofAlgEquiv J).symm.toRingEquiv.toRingHom.comp u, ?_⟩
  intro a
  change (ofAlgEquiv J).symm (u (of I A a)) = f a
  rw [hu.of a]
  exact ofAlgEquiv_symm_of J (f a)

end BMSZ.Theory.LeviExtension.Effective
