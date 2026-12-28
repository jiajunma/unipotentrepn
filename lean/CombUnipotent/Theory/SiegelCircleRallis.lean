import CombUnipotent.Theory.SiegelCircleRows

/-! # Lemma 7.9(d) at k = 2 with the compact oscillator assertion discharged -/

noncomputable section

namespace BMSZ.Theory.SiegelCircle
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

open SiegelRankOne
variable {s : Kind} {xs : DualPart} {A U R : ClassicalGroup} {q : Orbit.Signs}
  (F : ClassicalGroup.Family A U R s xs q)
  (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2) (i : Cases s xs)

section
include hs hc hk

theorem free : SphericalFree F i := by
  intro y hy
  apply no_fixed (F.d i).D₀.basis y
  intro z hz
  obtain ⟨k,hg,hv⟩ := element F hs hc hk i hz
  let T := (F.d i).ambient.atPoint (k.val,1)
  refine ⟨T,?_,hy k⟩
  apply covariance (F.d i).D₀.howe (grading F hc i) (definite F hc hk i) hg hz
  · have he := (F.d i).D₀.implements (k.val,1)
    simpa only [map_one] using he
  · exact (Fock.vacuum_line (F.d i).D₀ (h := k.val) (g := 1) k.prop
      (Kernel.compact _).one_mem).1.trans (congrArg (· • Vacuum.vector (F.n i)) hv)

theorem no_fixed_quotient (ht : Plain F) : NoFixed F i := noFixed ht i (free F hs hc hk i)

end

open ClassicalGroup.Family
variable {P : SiegelProblem} (H : Data P) (h : P.s = .Cstar) (hn : P.xs.sum = 2)
include H h hn

theorem upper : SiegelCharacter.Upper P.factors :=
  SiegelRankOne.upper H h hn (no_fixed_quotient P.family P.setup h hn · (plain P h hn))

theorem rallis (Z : P.family.Residue (Lower P.xs)) : P.Rallis :=
  of_oscillator H h hn (free P.family P.setup h hn) Z

theorem iff_residue : P.Rallis ↔ Nonempty (P.family.Residue (Lower P.xs)) :=
  SiegelRankOne.iff_residue H h hn (free P.family P.setup h hn)

end BMSZ.Theory.SiegelCircle
