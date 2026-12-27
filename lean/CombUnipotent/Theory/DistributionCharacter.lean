import CombUnipotent.Unitary.Series

/-! # Scoped Harish-Chandra character theory and the normalized constant term -/

noncomputable section

namespace BMSZ.Theory
open MeasureTheory

/-- Test functions, the smooth category and the trace distribution of
an action. The test space in the application is C_c^∞(G). -/
structure CharacterSpace (G : Type) [Group G] where
  test : Submodule ℂ (G → ℂ)
  cw : Set (Action G)
  trace : Action G → (test →ₗ[ℂ] ℂ)

namespace CharacterSpace
variable {G M : Type} [Group G] [Group M]

/-- Independence of the characters of inequivalent irreducibles.
Neither an orbit nor a special unipotent packet appears here. -/
def Independent (X : CharacterSpace G) : Prop :=
  ∀ (I : Type) (π : I → Action G), (∀ i, π i ∈ X.cw) → (∀ i, (π i).Simple) →
    (∀ i j, ∀ e : (π i).V ≃L[ℂ] (π j).V,
      (π i).Intertwines (π j) e.toContinuousLinearMap → i = j) →
    LinearIndependent ℂ (X.trace ∘ π)

/-- Character additivity for closed inclusions and open quotients. -/
def Additive (X : CharacterSpace G) : Prop :=
  (∀ V ∈ X.cw, Subsingleton V.V → X.trace V = 0) ∧
  ∀ U ∈ X.cw, ∀ V ∈ X.cw, ∀ W ∈ X.cw,
    UnitaryLift.ShortExact U V W → X.trace V = X.trace U + X.trace W

/-- The actual parabolic data. With left covariance and right translation,
use p = mn, and the positive square root of the modulus in the
covariance. The two measures are normalized by the given Haar formula.
The relation records the designated normalized induction models. -/
structure Parabolic (M G : Type) [Group M] [Group G] where
  source : CharacterSpace M
  target : CharacterSpace G
  K : Subgroup G
  N : Subgroup G
  [measK : MeasurableSpace K]
  [measN : MeasurableSpace N]
  dk : Measure K
  dn : Measure N
  embed : M →* G
  modulus : M →* ℝ
  positive : ∀ m, 0 < modulus m
  constantTerm : target.test →ₗ[ℂ] source.test
  integral : ∀ f : target.test, ∀ m : M,
    (constantTerm f).val m = (Real.sqrt (modulus m) : ℂ) *
      ∫ k : K, ∫ n : N, f.val (k.val⁻¹ * embed m * n.val * k.val) ∂dn ∂dk
  models : Set (Action M × Action G)

/-- The ordinary normalized induction character formula. -/
def Parabolic.Formula (p : Parabolic M G) : Prop :=
  ∀ X Y, (X,Y) ∈ p.models → ∀ f : p.target.test,
    p.target.trace Y f = p.source.trace X (p.constantTerm f)

end CharacterSpace

end BMSZ.Theory
