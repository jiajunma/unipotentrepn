import CombUnipotent.Orbit.Eigenflag.EvaluationQuotient

/-! # Residue algebras of split projections -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A S : Type*} [Field K] [CommRing A] [Algebra K A] [CommRing S] [Algebra K S]
  {f : A →ₐ[K] S} {g : S →ₐ[K] A} {I : Ideal A} {J : Ideal S}

/-- A split projection induces an isomorphism on contraction
quotients, with prescribed inverse on every scalar. -/
theorem split_residue (hf : I = J.comap f.toRingHom) (hg : ∀ z, f (g z) = z) :
    ∃ e : (A ⧸ I) ≃ₐ[K] (S ⧸ J),
      (∀ a, e (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J (f a)) ∧
      ∀ z, e.symm (Ideal.Quotient.mk J z) = Ideal.Quotient.mk I (g z) := by
  have hi : J ≤ I.comap g.toRingHom := by
    intro z hz
    rw [hf]
    change f (g z) ∈ J
    rwa [hg]
  let F := Ideal.quotientMapₐ J f hf.le
  let G := Ideal.quotientMapₐ I g hi
  have hl : F.comp G = AlgHom.id K (S ⧸ J) := by
    apply AlgHom.ext
    intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J (f (g z)) = Ideal.Quotient.mk J z
    rw [hg]
  have hr : G.comp F = AlgHom.id K (A ⧸ I) := by
    apply AlgHom.ext
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (g (f a)) = Ideal.Quotient.mk I a
    apply Ideal.Quotient.eq.mpr
    rw [hf]
    change f (g (f a) - a) ∈ J
    rw [map_sub,hg,sub_self]
    exact J.zero_mem
  exact ⟨AlgEquiv.ofAlgHom F G hl hr,fun _ ↦ rfl,fun _ ↦ rfl⟩

end BMSZ.Orbit.Eigenflag
