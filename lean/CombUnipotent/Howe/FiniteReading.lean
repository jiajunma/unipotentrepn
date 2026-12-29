import CombUnipotent.Howe.FiniteGraded
import CombUnipotent.Howe.RowCover
import CombUnipotent.Analysis.IntegralCycleFamilySubquotient
import CombUnipotent.Analysis.IntegralCycleReflectionDecode

/-!
# Marked cycles in arbitrary finite coordinates

The marking of the actual action determines the integral stabilizer
class, with no choice of a good filtration in the answer. The row
exponent realizes the same compact normalization as the family.
-/

noncomputable section
namespace BMSZ.AC
open Module Orbit Orbit.MYD ClassicalSpace ClassicalSpace.PolarOrbit _root_.ILS
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized Cayley.KS
open Cycle Cycle.Stabilizer BMSZ.Howe.SmoothTower
open scoped Classical Fibres

variable {S : ClassicalGroup} {xs : DualPart} {w : MarkedCycle} {d : S.CoverData}
  {E X : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup X] [Module ℂ X]
  {π : S.G →* (E →L[ℂ] E)} {M : HC (rowCover S) X} {j : X →ₗ[ℂ] E}

abbrev rowIndex (S : ClassicalGroup) (xs : DualPart) :=
  (orbitRanks_placed S.space xs).index (rowCover S)

theorem row_correction (S : ClassicalGroup) :
    Correction (rowCover S) (SquareRoot.root S.space S.sig.kind) :=
  (row_classical S).vacuum_correction

def rowClass (S : ClassicalGroup) (xs : DualPart) : MarkedCycle →ₗ[ℤ] KGroup (rowCover S) xs :=
  decode (rowIndex S xs) (FamilyBounds.kind S) (row_correction S)

def HC.Filtration.Marks (U : HC.Filtration M) (xs : DualPart) (w : MarkedCycle) : Prop :=
  (Mixed.classes (rowCover S) xs).valid U.good.graded ∧
    ((Mixed.classes (rowCover S) xs).value U.good.graded,w) ∈
      paired (rowCover S) (orbitRanks S.space xs) S.sig.kind (SquareRoot.root S.space S.sig.kind)

theorem HC.Filtration.Marks.value {U : HC.Filtration M} (h : U.Marks xs w) :
    (Mixed.classes (rowCover S) xs).value U.good.graded = rowClass S xs w :=
  (paired_decode (rowIndex S xs) (FamilyBounds.kind S) (row_correction S) h.2).symm

theorem marked_at_row (h : (FamilyBounds.lines d xs).has π w) :
    FamilyBounds.Marked (rowIndex S xs)
      (FamilyBounds.covers d.standard.line (rowExponent S.sig.kind)) d.finite π
      (SquareRoot.root S.space S.sig.kind) w := by
  have lift (s : PolarOrbit.Cover (ClassicalLift.Points S) S.space)
      (e : s = FamilyBounds.shared S) (hs : Covers s (ClassicalLift.compactLift d.standard.line)) :
      FamilyBounds.Marked ((orbitRanks_placed S.space xs).index s) hs d.finite π
        (SquareRoot.root S.space S.sig.kind) w := by
    subst s
    exact h.2
  exact lift _ (row_cover S) _

variable [IsTopologicalAddGroup E]

theorem RealizesFinite.marked_cycle (hj : RealizesFinite d π M j)
    (hπ : CasselmanWallach d π) (hw : (FamilyBounds.lines d xs).has π w)
    (U : HC.Filtration M) : U.Marks xs w := by
  have := hπ.poly
  have := hπ.separated
  have := separating (X := E)
  obtain ⟨_,F,f,hf,hw'⟩ := marked_at_row hw
  obtain ⟨hu,he⟩ := hj.graded_reading f (row_classical S)
    (FamilyBounds.covers d.standard.line _) hf U
  refine ⟨hu,?_⟩
  rw [he]
  exact hw'

end BMSZ.AC
