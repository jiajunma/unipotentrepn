import CombUnipotent.Analysis.IntegralCycleFamilyCompletionRestriction
import CombUnipotent.Analysis.IntegralCycleFamilyWeakDiagrams
import CombUnipotent.Analysis.StarGenerationClosure

/-! # Compact finite comparison for the actual weak cycle in Lemma 7.12(d) -/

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

variable {A : ClassicalGroup} (d : A.CoverData) (xs : DualPart)

theorem restricts : (actual d xs).Restricts A.native.K.subtype := by
  intro X Y _ _ _ _ _ _ _ t r a b hx hy S hc hs p hp he hfin
  exact restriction d xs hx hy hc hs hp he hfin

/-- The bounded assignment satisfies the filtered comparison using
compact finite vectors on the actual analytic domain. -/
theorem filtered :
    (actual d xs).Filtered (A.native.paths d.finite) A.native.K.subtype
      (orbitRanks A.space xs) where
  criterion := Or.inr ⟨visible d xs,restricts d xs⟩
  filtration := by
    intro X _ _ _ _ _ _ t a h
    exact filtration d xs h

variable {U R : ClassicalGroup} {s : Kind} {q : Signs}
  {i : Cases s xs} (T : Diagrams A U R s xs q i)

theorem Diagrams.filtered :
    T.family.W.Filtered (U.native.paths (T.phase i).target.finite) U.native.K.subtype
      (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))) :=
  Weak.filtered (T.phase i).target _

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
