import CombUnipotent.Theory.DistributionSimple

/-! # Extend operations on simple characters to all trace distributions -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Langlands (pull)
open UnitaryLift (ShortExact)

namespace CharacterSpace
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {G H : Type} [Group G] [Group H]
    {X : CharacterSpace G} {I : Type}

def ClosedUnderSubobjects (X : CharacterSpace G) : Prop :=
  ∀ {U V W : Action G}, ShortExact U V W → V ∈ X.cw → U ∈ X.cw

variable (hx : X ∈ D.characters G) (hc : X.ClosedUnderSubobjects)

/-- The values outside the span of irreducible characters are immaterial. -/
def linearize (s : X.Spectrum → (X.test →ₗ[ℂ] ℂ))
    (hx : X ∈ D.characters G) (hc : X.ClosedUnderSubobjects) :
    (X.test →ₗ[ℂ] ℂ) →ₗ[ℂ] (X.test →ₗ[ℂ] ℂ) :=
  (Finsupp.linearCombination ℂ s).comp (spectrum hc hx).expand.leftInverse

theorem linearize_simple (s : X.Spectrum → (X.test →ₗ[ℂ] ℂ))
    {U : Action G} (hu : U ∈ X.cw) (su : U.Simple) :
    linearize s hx hc (X.trace U) = s ⟨X.trace U,U,hu,su,rfl⟩ := by
  let i : X.Spectrum := ⟨X.trace U,U,hu,su,rfl⟩
  let b := spectrum hc hx
  have h : b.expand (Finsupp.single i 1) = X.trace U := by
    rw [b.single,one_smul]
    exact i.property.choose_spec.2.2
  change Finsupp.linearCombination ℂ s (b.expand.leftInverse (X.trace U)) = s i
  rw [← h,LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (b.injective hx)),Finsupp.linearCombination_single,one_smul]

/-- A block projector specified by the irreducibles it fixes. -/
def projector (b : X.Block I) (hx : X ∈ D.characters G) (hc : X.ClosedUnderSubobjects) :
    (X.test →ₗ[ℂ] ℂ) →ₗ[ℂ] (X.test →ₗ[ℂ] ℂ) :=
  linearize (fun t ↦ if ∃ i, X.trace (b.π i) = t.val then t.val else 0) hx hc

theorem projector_fixed (b : X.Block I) (i : I) :
    projector b hx hc (X.trace (b.π i)) = X.trace (b.π i) := by
  unfold projector
  rw [linearize_simple hx hc _ (b.member i) (b.simple i)]
  exact ite_eq_left ⟨i,rfl⟩

theorem projector_zero (b : X.Block I) {U : Action G} (hu : U ∈ X.cw) (su : U.Simple)
    (disjoint : ∀ i, ¬ Nonempty (Action.Match (b.π i) U)) :
    projector b hx hc (X.trace U) = 0 := by
  unfold projector
  rw [linearize_simple hx hc _ hu su]
  apply ite_eq_right
  rintro ⟨i,e⟩
  exact disjoint i (simple_match hx (b.member i) hu (b.simple i) su e)

end CharacterSpace

end BMSZ.Theory
