import CombUnipotent.Howe.JointFrame

/-!
# Single-group data for the smooth recursion

Each chart uses the actual complex isometries on its own tangent
algebra. The only joint condition on the models is the normalization
of the two vacuum lines. The history supplies the rank inequality.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.Symplectic
open GoodOscillator BMSZ.Howe.JointTest
open scoped Classical

variable {S : ClassicalGroup} {R : Type} [Ring R] [Algebra ℂ R]
  {D : Directions S.G R} {v : Realization S D} {Z : Type} {z : Center S.sig Z R}
  (c : v.HarishChandra z)

/-- The matrix convention and the isometries of the defining space. -/
structure StandardCenter : Prop where
  chart : NormalizedChart c
  full : c.extra = Set.range (chartTwist v)

variable {c}

theorem StandardCenter.indices (h : StandardCenter c) :
    Set.range z.incl = (realInvariants v : Set R) := by
  apply (realInvariants_criterion v c.toFullCenter).mpr
  intro u _
  rw [h.full]
  refine ⟨fun a g ↦ a _ (Set.mem_range_self g),?_⟩
  rintro a σ ⟨g,rfl⟩
  exact a g

theorem StandardCenter.of_indexed (h : NormalizedChart c)
    (e : Set.range z.incl = (realInvariants v : Set R)) :
    ∃ b : v.HarishChandra z, StandardCenter b :=
  ⟨{c with toFullCenter := chartFullCenter v e},h,rfl⟩

end BMSZ.Theory.Paper.Howe

namespace BMSZ.Theory
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Symplectic
open GoodOscillator Paper.Howe BMSZ.Howe.JointTest
open scoped Classical

def MatrixCenter (S : Stage) : Prop :=
  ∃ (v : ModelAt S) (h : v.HarishChandra S.center), StandardCenter h

variable {S A : Stage} {x : ℕ} {X : Smooth A} {t : Theta S X x}

/-- These conditions are independent of a choice of differentiated
oscillator maps and of the actions of the centers in the oscillator. -/
structure RowCoordinates (t : Theta S X x) : Prop where
  target : MatrixCenter S
  source : MatrixCenter A
  lines : ∃ (m : S.toClassicalGroup.CoverData) (n : A.toClassicalGroup.CoverData),
    Two.Normalized t.Ω m.standard.line n.standard.line

theorem RowCoordinates.transfer (a : RowCoordinates t) (r : RowFrame t) : r.Transfer := by
  obtain ⟨_,h,u⟩ := a.target
  obtain ⟨_,h',u'⟩ := a.source
  exact frame_transfer r h h' a.lines u.chart u'.chart u.indices u'.indices

end BMSZ.Theory
