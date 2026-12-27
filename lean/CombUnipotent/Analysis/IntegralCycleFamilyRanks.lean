import CombUnipotent.Analysis.IntegralCycleFamilyGeometricInduction

/-! # Source ranks for the actual pairings and determinant choices -/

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

section
variable {A : ClassicalGroup} {xs : DualPart} {v : MarkedCycle} (d : A.CoverData)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {π : A.G →* (X →L[ℂ] X)}

/-- One actual filtration and its ranks suffice to apply the
source Schmid--Vilonen correspondence. -/
def ranked (xs : DualPart) (t : A.G → X →L[ℂ] X) (v : SYD.Cycle) :=
  ∃ Z : Layers A.V X, Layers.Good (A.native.paths d.finite) A.native.K.subtype t Z ∧
    (orbitRanks A.space xs).reads Z.Gr v

theorem ranks (h : (assignment d xs).has π v) : ranked d xs (⇑π) (MYD.forget v) := by
  obtain ⟨_,_,Z,g,hg,rfl⟩ := h
  exact ⟨Z,g,((index A xs).forgets (shared_normal A)).reads (shared_covers d) hg⟩

variable [ContinuousSMul ℂ X]

theorem ranked.twist (χ : A.G →* ℂ) (hχ : ∀ g, χ g * χ g = 1)
    {w : SYD.Cycle} (h : ranked d xs (⇑π) w) : ranked d xs (byCharacter χ (⇑π)) w := by
  obtain ⟨Z,g,hg⟩ := h
  have hD : (A.native.paths d.finite).Doubles := fun i y ↦
    ((A.native.axes d.finite).axis i).add y y
  exact ⟨Z,g.character hD χ hχ,hg⟩

theorem determinant_ranks (δ : Bool) (h : (assignment d xs).has π v) :
    ranked d xs (byCharacter (choice A δ) (⇑π)) (MYD.forget v) :=
  ranked.twist d _ (choice_square A δ) (ranks d h)

end

variable {A : ClassicalGroup} (d : A.CoverData) (xs : DualPart) (W : WeakAC.{0} A.G)

/-- A one-way rank reading, restricted to representations with a good
filtration. -/
def accepts : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [ContinuousSMul ℂ X] {t : A.G → X →L[ℂ] X} {v : SYD.Cycle},
      ranked d xs t v → W.has t v

theorem graded_accepts (h : W.Graded (A.native.paths d.finite) A.native.K.subtype
    (orbitRanks A.space xs)) : accepts d xs W := by
  rintro X _ _ _ _ t v ⟨Z,g,hg⟩
  exact (h g).mpr hg

theorem forgets (h : accepts d xs W) (χ : A.G →* ℂ) (hχ : ∀ g, χ g * χ g = 1) :
    InductionStep.Forgets (assignment d xs) W χ := by
  intro X _ _ _ _ π v hv
  exact h (ranked.twist d χ hχ (ranks d hv))

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
