import CombUnipotent.Analysis.IntegralTenProgram

/-! # Transferring Theorem 10.2 to the actual row of (3.16) -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}

/-- The associated-cycle operation of a specified character. -/
def CharacterAction (S : Stage) (γ : UnitaryCharacter S.G)
    (M : MarkedCycle →ₗ[ℤ] MarkedCycle) : Prop :=
  ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [ContinuousSMul ℂ Y]
    {t : S.G →* (Y →L[ℂ] Y)} {v}, S.cycles.has t v → S.cycles.has (γ.twist t) (M v)

theorem trivial_action : CharacterAction S (UnitaryCharacter.trivial S.G) LinearMap.id := by
  intro Y _ _ _ _ t v hv
  rw [UnitaryCharacter.trivial_twist]
  exact hv

def Three.transform (M : MarkedCycle →ₗ[ℤ] MarkedCycle) (m : Three) : Three :=
  ⟨M m.integral,M m.full,M m.alg⟩

namespace Theta
variable {T : Theta S X x} {b : Witness X} {Λ : T.Integral b}
  {P : Program S A} {f g : Signs × Bool → Three}

/-- Read the first lift at the actual signature, before the final twist.
Only identification of the two objects and the character operation are
assumed here. All equalities between the different lifts are proved below. -/
structure Reads (T : Theta S X x) {b : Witness X} (Λ : T.Integral b)
    (P : Program S A) (f : Signs × Bool → Three) : Prop where
  before : CharacterAction A T.before (inputMap P.before)
  after : CharacterAction S T.after (outputMap P.after)
  full : S.cycles.has (Symplectic.full T.Ω T.input) (f P.index).full
  integral : S.cycles.has ((Symplectic.target T.Ω).onQuotient Λ.matrix) (f P.index).integral

theorem Reads.source (h : Reads T Λ P f) (ha : A.cycles.has X.π A.cycle) :
    A.cycles.has T.input (SectionTen.source A.cycle P.before) := by
  rw [← input_eq]
  exact h.before ha

def Reads.matching (h : Reads T Λ P f)
    (he : Equalities S.sig.kind P.orbit A.signs A.cycle f g) :
    T.Matching b Λ where
  m := Three.transform (outputMap P.after) (f P.index)
  full := h.after h.full
  integral := h.after h.integral
  equal := by
    have h₁ := (he P.index P.in_tests).1
    exact ⟨(congrArg _ h₁.1).trans P.formula_eq,
      (congrArg _ h₁.2.1).trans P.formula_eq,(congrArg _ h₁.2.2).trans P.formula_eq⟩
  visible := P.visible

/-- The two inequalities on all tests, together with the weak sum of
Lemma 10.6. Neither equality at the first lift is a field. -/
structure Estimates (P : Program S A) (f g : Signs × Bool → Three) : Prop where
  upper : ∀ i ∈ tests S.sig.kind P.orbit.sum,
    (f i).bounded (formula S.sig.kind P.orbit A.signs i.1 (source A.cycle i.2)) ∧
    (g i).bounded (secondMap S.sig.kind P.orbit A.signs i.1 (f i).integral)
  sum : Total S.sig.kind P.orbit A.signs A.cycle g

theorem Estimates.exact (h : Estimates P f g) :
    Equalities S.sig.kind P.orbit A.signs A.cycle f g := by
  have e := P.setup
  intro i hi
  have hb (k) (hk : k ∈ tests S.sig.kind P.orbit.sum) :
      Bounds S.sig.kind P.orbit A.signs k.1 (source A.cycle k.2)
        (f k).integral (g k).integral :=
    ⟨(h.upper k hk).1.effective,(h.upper k hk).1.le,(h.upper k hk).2.le⟩
  obtain ⟨he,he'⟩ := equality e.good e.part e.size e.row e.star_even P.member
    (fun k ↦ (f k).integral) (fun k ↦ (g k).integral) hb h.sum i hi
  exact ⟨Comparison.exact (h.upper i hi).1 he,Comparison.exact (h.upper i hi).2 he'⟩

theorem of_estimates (D : T.Theory) (hp : Predecessor A) (h : Result X)
    (r : Reads T Λ P f) (m : Estimates P f g) :
    Result T.rep ∧ T.Identifies Λ :=
  T.induction_step D hp h (r.matching m.exact)

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
