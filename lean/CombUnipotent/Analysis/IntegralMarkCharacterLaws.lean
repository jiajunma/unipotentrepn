import CombUnipotent.Analysis.IntegralMarkCharacterFiltered

/-! # Deriving both determinant laws from compact graded-module data -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Characters
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}

open _root_.ILS
variable {p q r l : ℕ}
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.Symplectic _root_.ACResult

variable {S : Stage} {I : Type*} [Fintype I]
  {P : Moment.Paths S.V S.G I}
  {Z : Moment.Associated.{0} (Moment.Poly S.V) S.native.K MarkedCycle}

/-- The compact action on a graded module in the domain of the cycle theory. -/
def GradedLaw (Z : Moment.Associated.{0} (Moment.Poly S.V) S.native.K MarkedCycle)
    (p q : ℕ) : Prop :=
  ∀ {M : Type} [AddCommGroup M] [Module (Moment.Poly S.V) M] [Module ℂ M]
    [IsScalarTower ℂ (Moment.Poly S.V) M] (u : S.native.K → M →+ M), Z.valid u →
    let u' := scale (fun k ↦ restriction S k p q) u
    Z.valid u' ∧ Z.value u' = linearTwist ((-1)^p) ((-1)^q) (Z.value u)

/-- A possibly partial cycle theory. The extra predicate collects the topology
and admissible representation domain independent of the filtration. -/
structure Realization (P : Moment.Paths S.V S.G I)
    (Z : Moment.Associated.{0} (Moment.Poly S.V) S.native.K MarkedCycle) where
  domain : ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [ContinuousSMul ℂ Y],
    (S.G →* (Y →L[ℂ] Y)) → Prop
  stable : ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [ContinuousSMul ℂ Y]
    (t : S.G →* (Y →L[ℂ] Y)) (χ : UnitaryCharacter S.G), domain t →
      (∀ g, χ.val g * χ.val g = 1) → domain (χ.twist t)
  read : ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [ContinuousSMul ℂ Y]
    (t : S.G →* (Y →L[ℂ] Y)) (v : MarkedCycle),
    S.cycles.has t v ↔ domain t ∧ ∃ (F : Moment.Layers S.V Y)
      (hF : Moment.Layers.Good P S.native.K.subtype (⇑t) F),
        Z.valid hF.compact ∧ Z.value hF.compact = v

theorem action (R : Realization P Z) (hp : P.Doubles)
    (h : OrthogonalSign S) (χ : UnitaryCharacter S.G)
    (he : ∀ k : S.native.K, χ.val k = restriction S k p q) (hz : GradedLaw Z p q) :
    CharacterAction S χ (linearTwist ((-1)^p) ((-1)^q)) := by
  intro Y _ _ _ _ t v hv
  obtain ⟨ht,F,hF,hu,rfl⟩ := (R.read t v).mp hv
  have hc := quadratic S h χ.val he
  obtain ⟨h',h₁⟩ := filtered hF hp χ hc (c := fun k ↦ restriction S k p q) he
  refine (R.read _ _).mpr ⟨R.stable t χ ht hc,F,h',?_⟩
  rw [h₁]
  exact hz hF.compact hu

theorem characterLaw (R : Realization P Z) (hp : P.Doubles)
    (hz : OrthogonalSign S → GradedLaw Z 1 1 ∧ GradedLaw Z 0 1) : CharacterLaw S where
  det h χ he := by
    intro Y _ _ _ _ t v hv
    simpa only [pow_one] using action R hp h χ (fun k ↦ (he k).trans (native_det S k).symm) (hz h).1 hv
  grade h χ he := by
    intro Y _ _ _ _ t v hv
    simpa only [pow_zero,pow_one] using action R hp h χ (fun k ↦ (he k).trans (native_grade S k).symm) (hz h).2 hv

end BMSZ.ClassicalSpace.PolarOrbit.Characters
