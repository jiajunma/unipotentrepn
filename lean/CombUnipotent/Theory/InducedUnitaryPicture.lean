import CombUnipotent.Theory.InducedUnitary
import CombUnipotent.Analysis.SphericalVectorPicture

/-! # The change of variables for normalized compact induction -/

noncomputable section

namespace BMSZ.Theory.InducedUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

variable {G H : Type} [Group G] [Group H]
  {K : Type*} [TopologicalSpace K] [MeasurableSpace K] {dk : Measure K}
  {X : Action H} {Y : Action G}

/-- Geometric compact coordinates and a scalar Jacobian formula. No continuity
of the chosen Levi representative is needed. The normalization may include
a complex phase in addition to the positive half-density. -/
structure Picture (dk : Measure K) (X : Action H) (Y : Action G)
    extends Restriction K X Y where
  κ : G → K → K
  levi : G → K → H
  j : G → K → ℂ
  translate : ∀ g x k, eval k (Y.act g x) = j g k • X.act (levi g k) (eval (κ g k) x)
  jac : ∀ (g : G) (f : K → ℝ), Continuous f →
    (∫ k, Complex.normSq (j g k) * f (κ g k) ∂dk) = ∫ k, f k ∂dk

namespace Picture

variable (D : Picture dk X Y) {Q : Hermitian X.V}

theorem translate_coefficient
    (hu : ∀ g x y, Q.B (X.act g x) (X.act g y) = Q.B x y) (g : G) (x y : Y.V) (k : K) :
    D.coefficient Q (Y.act g x) (Y.act g y) k =
      (Complex.normSq (D.j g k) : ℂ) * D.coefficient Q x y (D.κ g k) := by
  rw [Restriction.coefficient,Restriction.coefficient,D.translate,D.translate,Q.smul,
    Q.smul_right,hu,← mul_assoc,Complex.mul_conj]

variable [CompactSpace K] [OpensMeasurableSpace K] [IsFiniteMeasureOnCompacts dk]

/-- The scalar identity is only needed on continuous real test functions.
The covariance formula itself gives an integrable complex pullback. -/
theorem change_integral (g : G) (f u : K → ℂ) (hf : Continuous f)
    (hu : Integrable u dk)
    (he : ∀ k, u k = (Complex.normSq (D.j g k) : ℂ) * f (D.κ g k)) :
    (∫ k, u k ∂dk) = ∫ k, f k ∂dk := by
  have hi : Integrable f dk := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · refine (integral_re hu).symm.trans (Eq.trans ?_ (integral_re hi))
    refine Eq.trans ?_ (D.jac g _ hf.re)
    exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦
      (congrArg Complex.re (he k)).trans (Complex.re_ofReal_mul _ _))
  · refine (integral_im hu).symm.trans (Eq.trans ?_ (integral_im hi))
    refine Eq.trans ?_ (D.jac g _ hf.im)
    exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦
      (congrArg Complex.im (he k)).trans (Complex.im_ofReal_mul _ _))

theorem invariant (hc : Continuous (fun p : X.V × X.V ↦ Q.B p.1 p.2))
    (hu : ∀ g x y, Q.B (X.act g x) (X.act g y) = Q.B x y) (g : G) (x y : Y.V) :
    (D.form Q hc dk).B (Y.act g x) (Y.act g y) = (D.form Q hc dk).B x y :=
  D.change_integral g _ _ (D.continuous_coefficient Q hc x y)
    (D.integrable Q hc dk _ _) (D.translate_coefficient hu g x y)

include D in
theorem unitarizable [dk.IsOpenPosMeasure] (h : UnitaryLift.Unitarizable X) :
    UnitaryLift.Unitarizable Y := by
  obtain ⟨Q,hc,hp,hu⟩ := h
  exact ⟨D.form Q hc dk,D.continuous_form Q hc dk,D.definite Q hc dk hp,D.invariant hc hu⟩

end Picture

section Iwasawa
variable [TopologicalSpace G] {L : Subgroup G} [MeasurableSpace L] {dl : Measure L}

/-- Reuse the scalar Jacobian already used for the spherical representation. -/
def ofIwasawa (A : Analysis.Positive.Iwasawa dl) (R : Restriction L X Y) (m : G → H)
    (ht : ∀ (g : G) (x : Y.V) (k : L), R.eval k (Y.act g x) =
      (A.j (k*g) : ℂ) • X.act (m (k*g)) (R.eval (A.κ (k*g)) x)) :
    Picture dl X Y where
  toRestriction := R
  κ g k := A.κ (k*g)
  levi g k := m (k*g)
  j g k := A.j (k*g)
  translate := ht
  jac g f hf := by simpa only [Complex.normSq_ofReal,pow_two] using A.jac g f hf

end Iwasawa

end BMSZ.Theory.InducedUnitary
