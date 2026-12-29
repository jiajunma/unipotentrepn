import CombUnipotent.Orbit.Eigenflag.FiniteProjectiveChart
import CombUnipotent.Orbit.Eigenflag.FiniteFibreCompletion

/-! # Evaluation over a point of an affine base and scaling the projective coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R]
  {S : Set ((R →ₐ[k] k) × (σ → k))} {x : R →ₐ[k] k} {z : σ → k}

/-- Evaluation of a relative polynomial at an ordinary point of
the base and a vector of projective coordinates. -/
def cone_eval (x : R →ₐ[k] k) (z : σ → k) : MvPolynomial σ R →ₐ[k] k where
  __ := eval₂Hom x.toRingHom z
  commutes' a := by
    change eval₂ _ _ (C (algebraMap k R a)) = _
    rw [eval₂_C]
    exact x.commutes a

theorem cone_eval_C (x : R →ₐ[k] k) (z : σ → k) (a : R) :
    cone_eval x z (C a) = x a := eval₂_C x.toRingHom z a

theorem cone_eval_X (x : R →ₐ[k] k) (z : σ → k) (i : σ) :
    cone_eval x z (X i) = z i := eval₂_X _ _ _

theorem cone_eval_ext (y : MvPolynomial σ R →ₐ[k] k)
    (h : ∀ a, y (C a) = x a) : y = cone_eval x (fun i ↦ y (X i)) := by
  apply AlgHom.ext
  have he : y.toRingHom = (cone_eval x (fun i ↦ y (X i))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a ↦ (h a).trans (cone_eval_C x _ a).symm)
      (fun i ↦ (cone_eval_X x (fun j ↦ y (X j)) i).symm)
  intro p
  exact DFunLike.congr_fun he p

theorem cone_eval_smul {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d)
    (x : R →ₐ[k] k) (c : k) (z : σ → k) :
    cone_eval x (c • z) p = c ^ d * cone_eval x z p := by
  have he := hp.eval₂_smul x.toRingHom (algebraMap k R c) z
  rw [map_pow,show x.toRingHom (algebraMap k R c) = c from x.commutes c] at he
  exact he

end BMSZ.Orbit.Eigenflag
