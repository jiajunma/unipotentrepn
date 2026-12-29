import CombUnipotent.Orbit.Eigenflag.ResidueMap

/-! # Involutions preserving the ideal of completion -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open AdicCompletion

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  {I : Ideal A} {f : A →ₐ[K] A}

/-- An involution preserving an ideal acts on the completion
by substitution on every residue algebra. -/
theorem complete_involution (hf : Function.Involutive f)
    (hi : I.map f.toRingHom ≤ I) :
    ∃ e : AdicCompletion I A ≃ₐ[K] AdicCompletion I A,
      Function.Involutive e ∧ ∀ a, e (of I A a) = of I A (f a) := by
  obtain ⟨u,hu⟩ := realize_residues hi
  have hs : Function.Involutive u := by
    intro x
    apply ext_evalₐ
    intro n
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    have h := hu (u x) n _ (hu x n _ ha)
    change Ideal.Quotient.mk (I^n) (f (f a)) = _ at h
    rw [hf a] at h
    exact h.symm.trans ha
  let v : AdicCompletion I A →ₐ[K] AdicCompletion I A :=
    { u with
      commutes' := fun c ↦ by
        rw [AdicCompletion.algebraMap_apply]
        exact (hu.of _).trans (congrArg (of I A) (f.commutes c)) }
  have hv : v.comp v = AlgHom.id K _ := AlgHom.ext hs
  exact ⟨AlgEquiv.ofAlgHom v v hv hv,hs,hu.of⟩

end BMSZ.Orbit.Eigenflag
