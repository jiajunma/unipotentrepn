import CombUnipotent.Theory.GeneralLinearUnitaryData

/-! # The local comparison with the normalized smooth models in Counting, §2.4 -/

noncomputable section

namespace BMSZ.Theory.GLUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open InducedUnitary UnitaryLift

variable {G : Type} [_root_.Group G] [TopologicalSpace G]
  {Q : Subgroup G} {χ : Q →* ℂ} {X : Action G}

/-- The standard compact picture for a character of the parabolic itself.
The identity on Q fixes the scalar in the covariance relation. -/
structure FromCharacter (Q : Subgroup G) (χ : Q →* ℂ) (X : Action G) where
  K : Subgroup G
  [compact : CompactSpace K]
  [meas : MeasurableSpace K]
  [opens : OpensMeasurableSpace K]
  dk : Measure K
  [finite : IsFiniteMeasureOnCompacts dk]
  [support : dk.IsOpenPosMeasure]
  split : Decomposition Q dk
  sections : Sections split (line χ) X
  identity : sections.levi = id

attribute [instance] FromCharacter.compact FromCharacter.meas FromCharacter.opens
  FromCharacter.finite FromCharacter.support

theorem FromCharacter.formula (M : FromCharacter Q χ X) (q : Q) (g : G) (x : X.V) :
    M.sections.realize x (q*g) =
      ((Real.sqrt (M.split.δ q) : ℂ) * χ q) • M.sections.realize x g := by
  rw [M.sections.covariance,M.identity,id_eq,mul_smul]
  rfl

theorem FromCharacter.unitary (M : FromCharacter Q χ X)
    (hχ : ∀ q, Complex.normSq (χ q) = 1) : Unitarizable X :=
  M.sections.unitarizable (line_unitary hχ)

/-- Actual actions representing the classes in the counting model. -/
structure Family (L : A.Linear) where
  rep : L.model.U → Action (Group L.quaternionic L.rows)

namespace Family
variable {L : A.Linear} (F : Family L)

/-- External identification of the assigned class with the standard
smooth sections and the parabolic change of variables, for each painting. -/
def Models : Prop := ∀ p, Nonempty (FromCharacter (parabolic L.quaternionic L.rows)
  (inducing L.quaternionic p) (F.rep (L.parameter p)))

theorem parameter_unitary (M : F.Models) (p) : Unitarizable (F.rep (L.parameter p)) :=
  (M p).some.unitary (inducing_norm _ p)

theorem unitary_of_surjective (M : F.Models) (hs : Function.Surjective L.parameter)
    (x : L.model.U) : Unitarizable (F.rep x) := by
  obtain ⟨p,rfl⟩ := hs x
  exact F.parameter_unitary M p

end Family

end BMSZ.Theory.GLUnitary
