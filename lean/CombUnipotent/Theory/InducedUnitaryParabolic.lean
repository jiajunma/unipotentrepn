import CombUnipotent.Theory.InducedUnitaryPicture

/-! # The normalized parabolic model in Construction, Theorem 2.3 -/

noncomputable section

namespace BMSZ.Theory.InducedUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {X : Action H} {Y : Action G}

/-- The geometric inputs in the convention G = Q K. Here δ is the
parabolic modulus, before taking its positive square root. -/
structure Decomposition (Q : Subgroup G) {K : Subgroup G} [MeasurableSpace K]
    (dk : Measure K) where
  δ : Q →* ℝ
  positive : ∀ q, 0 < δ q
  q : G → Q
  κ : G → K
  factor : ∀ a, (q a : G) * (κ a : G) = a
  jac : ∀ (g : G) (f : K → ℝ), Continuous f →
    (∫ k : K, δ (q (k*g)) * f (κ (k*g)) ∂dk) = ∫ k, f k ∂dk

/-- Smooth sections map continuously to continuous functions with the
compact-open topology. The choice of Levi representatives need not be a
homomorphism, allowing a central quotient of the two inducing groups. -/
structure Sections (D : Decomposition Q dk) (X : Action H) (Y : Action G) where
  realize : Y.V →L[ℂ] C(G,X.V)
  faithful : Function.Injective realize
  levi : Q → H
  covariance : ∀ (q : Q) (a : G) x, realize x (q*a) =
    (Real.sqrt (D.δ q) : ℂ) • X.act (levi q) (realize x a)
  translate : ∀ g a x, realize (Y.act g x) a = realize x (a*g)

namespace Sections
variable {D : Decomposition Q dk} (S : Sections D X Y)

theorem decompose (a : G) (x : Y.V) :
    S.realize x a = (Real.sqrt (D.δ (D.q a)) : ℂ) •
      X.act (S.levi (D.q a)) (S.realize x (D.κ a)) := by
  simpa only [D.factor] using S.covariance (D.q a) (D.κ a) x

theorem separates (x : Y.V) (h : ∀ k : K, S.realize x k = 0) : x = 0 := by
  apply S.faithful
  apply ContinuousMap.ext
  intro a
  rw [S.decompose,h,map_zero,smul_zero,map_zero]
  rfl

def restrict : Y.V →L[ℂ] C(K,X.V) :=
  (ContinuousMap.compCLM ℂ X.V ⟨Subtype.val,continuous_subtypeVal⟩).comp S.realize

variable [CompactSpace K]

def restriction : Restriction K X Y where
  eval k := ((ContinuousMap.evalCLM ℂ k).comp S.restrict).toLinearMap
  joint := (S.restrict.continuous.comp continuous_fst).eval continuous_snd
  separates := S.separates

def picture : Picture dk X Y where
  toRestriction := S.restriction
  κ g k := D.κ (k*g)
  levi g k := S.levi (D.q (k*g))
  j g k := Real.sqrt (D.δ (D.q (k*g)))
  translate g x k := (S.translate g k x).trans (S.decompose (k*g) x)
  jac g f hf := by
    simp only [Complex.normSq_ofReal,Real.mul_self_sqrt (D.positive _).le]
    exact D.jac g f hf

variable [OpensMeasurableSpace K] [IsFiniteMeasureOnCompacts dk] [dk.IsOpenPosMeasure]

include S in
theorem unitarizable (h : UnitaryLift.Unitarizable X) : UnitaryLift.Unitarizable Y :=
  S.picture.unitarizable h

end Sections

end BMSZ.Theory.InducedUnitary
