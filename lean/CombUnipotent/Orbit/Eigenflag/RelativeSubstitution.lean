import CombUnipotent.Orbit.Eigenflag.ConeEvaluation

/-! # Pullback of relative polynomials under a base and fibre substitution -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {k R S : Type} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {I : Ideal R} {J : Ideal S} {X₀ Y₀ : Type*}
  {a : X₀ → R →ₐ[k] k} {b : Y₀ → S →ₐ[k] k}

open MvPolynomial

variable {σ : Type}

/-- Substitution in the relative variables with simultaneous
substitution of the base polynomials. -/
def relative_substitution (f : R →ₐ[k] S) (z : σ → S) :
    MvPolynomial σ R →ₐ[k] S where
  __ := eval₂Hom f.toRingHom z
  commutes' c := by
    change eval₂ _ _ (C (algebraMap k R c)) = _
    rw [eval₂_C]
    exact f.commutes c

theorem relative_substitution_C (f : R →ₐ[k] S) (z : σ → S) (p : R) :
    relative_substitution f z (C p) = f p :=
  eval₂_C f.toRingHom z p

theorem relative_substitution_X (f : R →ₐ[k] S) (z : σ → S) (i : σ) :
    relative_substitution f z (X i) = z i :=
  eval₂_X _ _ _

theorem relative_substitution_eval (f : R →ₐ[k] S) (z : σ → S)
    (w : S →ₐ[k] k) {x : R →ₐ[k] k} {u : σ → k}
    (hf : ∀ p, w (f p) = x p) (hz : ∀ i, w (z i) = u i)
    (q : MvPolynomial σ R) :
    w (relative_substitution f z q) = cone_eval x u q := by
  have h : (w.comp (relative_substitution f z)).toRingHom = (cone_eval x u).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro p
      change w (relative_substitution f z (C p)) = cone_eval x u (C p)
      rw [relative_substitution_C,cone_eval_C,hf]
    · intro i
      change w (relative_substitution f z (X i)) = cone_eval x u (X i)
      rw [relative_substitution_X,cone_eval_X,hz]
  exact DFunLike.congr_fun h q

theorem eval_substitution (f : σ → S) (w : S →ₐ[k] k) (t : σ → k)
    (hf : ∀ i, w (f i) = t i) (p : MvPolynomial σ k) : w (aeval f p) = aeval t p := by
  have he : w.comp (aeval f) = aeval t := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,hf,aeval_X]
  exact DFunLike.congr_fun he p

end BMSZ.Orbit.Eigenflag
