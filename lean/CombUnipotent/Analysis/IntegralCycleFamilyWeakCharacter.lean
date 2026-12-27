import CombUnipotent.Analysis.IntegralCycleFamilyWeakVisible
import CombUnipotent.Analysis.IntegralCycleGradedLaw

/-! # The actual determinant character and the weak forgetful map -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

variable {A : ClassicalGroup} (d : A.CoverData) {xs : DualPart}

/-- The ambient and restricted determinant tests are genuine continuous
unitary characters of the actual classical groups. -/
def unit (A : ClassicalGroup) (δ : Bool) : UnitaryCharacter A.G where
  val := choice A δ
  cont := by
    cases δ
    · exact continuous_const
    have h (g : A.G) : choice A true g = (A.matrix.matrix (A.native.cover.proj g)).det := by
      change LinearMap.det (A.matrix.rep (A.native.cover.proj g)).val.toLinearMap = _
      rw [← LinearMap.det_toMatrix A.space.polarBasis]
      rfl
    change Continuous (fun g ↦ choice A true g)
    rw [funext h]
    exact (A.native.native.continuous.comp A.native.cover.cont).matrix_det
  unit g := by
    have h := congrArg norm (choice_square A δ g)
    rw [norm_mul,norm_one] at h
    nlinarith [norm_nonneg (choice A δ g)]

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [ContinuousSMul ℂ X] {π : A.G →* (X →L[ℂ] X)} {v : MarkedCycle}

/-- The bounded assignment itself transforms by the determinant mark,
without a multiplicity restriction on its value. -/
theorem determinant (ho : A.sig.kind = .B ∨ A.sig.kind = .D)
    (h : (assignment d xs).has π v) :
    (assignment d xs).has ((unit A true).twist π) (_root_.ACResult.linearTwist (-1) (-1) v) := by
  obtain ⟨hs,hu,F,f,hf,hv⟩ := h
  have hA := kind A
  have hd : A.space.d = 1 ∧ A.space.ε = 1 := by
    rw [hA.1,hA.2]
    rcases ho with h|h <;> rw [h] <;> exact ⟨rfl,rfl⟩
  have hχ (k : A.native.K) : (unit A true).val (A.native.K.subtype k) =
      Characters.character (shared A) 1 1 (compact d.standard.line k) := by
    rw [Characters.character_det]
    rfl
  have hD : (A.native.paths d.finite).Doubles := fun i y ↦
    ((A.native.axes d.finite).axis i).add y y
  obtain ⟨g,hg⟩ := Characters.filtered f hD (unit A true) (choice_square A true) hχ
  obtain ⟨hw,he⟩ := (index A xs).compact_twist (shared_normal A) (shared_covers d)
    hd.1 hd.2 1 1 hf
  refine ⟨fun x ↦ (unit A true).cont.smul (hs x),
    twist_admits hu continuous_subtypeVal (unit A true),F,g,?_,?_⟩
  · rw [hg]
    exact hw
  rw [hg]
  simpa only [pow_one,hv] using he

theorem character (xs : DualPart) (δ : Bool)
    (ho : δ = true → A.sig.kind = .B ∨ A.sig.kind = .D) :
    InductionStep.Forgets (assignment d xs) (actual d xs) (choice A δ) := by
  intro Y _ _ _ _ t w ht
  cases δ
  · have he : StarExact.weighted (choice A false) (⇑t) = ⇑t := by
      funext g
      exact one_smul ℂ _
    rw [he]
    exact forgets d xs ht
  exact ⟨_,_,rfl,determinant d (ho rfl) ht,
    DFunLike.congr_fun (forget_twist (Or.inr rfl) (Or.inr rfl)) w⟩

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
