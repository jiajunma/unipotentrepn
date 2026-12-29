import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Passing mutually inverse substitutions through vanishing ideals -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {k R S : Type} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {I : Ideal R} {J : Ideal S} {X₀ Y₀ : Type*}
  {a : X₀ → R →ₐ[k] k} {b : Y₀ → S →ₐ[k] k}

/-- Two polynomial substitutions inverse on points induce an
isomorphism on their rings modulo all vanishing equations. -/
theorem evaluation_quotient_equiv
    (ha : ∀ p, p ∈ I ↔ ∀ x, a x p = 0)
    (hb : ∀ q, q ∈ J ↔ ∀ y, b y q = 0)
    (e : Y₀ ≃ X₀) (f : R →ₐ[k] S) (g : S →ₐ[k] R)
    (hf : ∀ y p, b y (f p) = a (e y) p)
    (hg : ∀ x q, a x (g q) = b (e.symm x) q) :
    ∃ u : (R ⧸ I) ≃ₐ[k] (S ⧸ J),
      (∀ p, u (Ideal.Quotient.mk I p) = Ideal.Quotient.mk J (f p)) ∧
      ∀ q, u.symm (Ideal.Quotient.mk J q) = Ideal.Quotient.mk I (g q) := by
  have hi : I ≤ J.comap f.toRingHom := fun p hp ↦
    (hb (f p)).mpr fun y ↦ (hf y p).trans ((ha p).mp hp (e y))
  have hj : J ≤ I.comap g.toRingHom := fun q hq ↦
    (ha (g q)).mpr fun x ↦ (hg x q).trans ((hb q).mp hq (e.symm x))
  let F := Ideal.quotientMapₐ J f hi
  let G := Ideal.quotientMapₐ I g hj
  have hl : F.comp G = AlgHom.id k (S ⧸ J) := by
    apply AlgHom.ext
    intro y
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J (f (g q)) = Ideal.Quotient.mk J q
    exact Ideal.Quotient.eq.mpr ((hb _).mpr fun y ↦ by
      rw [map_sub,hf,hg,e.symm_apply_apply,sub_self])
  have hr : G.comp F = AlgHom.id k (R ⧸ I) := by
    apply AlgHom.ext
    intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (g (f p)) = Ideal.Quotient.mk I p
    exact Ideal.Quotient.eq.mpr ((ha _).mpr fun x ↦ by
      rw [map_sub,hg,hf,e.apply_symm_apply,sub_self])
  exact ⟨AlgEquiv.ofAlgHom F G hl hr,fun _ ↦ rfl,fun _ ↦ rfl⟩

end BMSZ.Orbit.Eigenflag
