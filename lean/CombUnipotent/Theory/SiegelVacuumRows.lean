import CombUnipotent.Theory.SiegelVacuumKernel

/-! # Both sets of signatures and the actual full lifts in Lemma 7.9 -/

noncomputable section

namespace BMSZ.Theory.SiegelVacuum
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg Analysis.Positive
open MeasureTheory RootDensity QuotientDual ActualMargins Symplectic.Two
open Real (exp exp_pos)

open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q} {I : Type}
  (Z : F.Residue I) (hs : Setup s xs q) (i : Cases s xs) (hc : s = .Cstar) (j : I)

include hs in
theorem size (F : ClassicalGroup.Family A U R s xs q) :
    (F.S i).sig.dim = xs.sum := by
  have hv : (0 : MarkedCycle) ∈ fibreSpan s.dual
      (DualPart.momentDescent xs (q.1+q.2)) q := Submodule.zero_mem _
  have hd := (test_data hs.part hs.star_even hv i.property).1
  exact (congrArg (fun u : Signs ↦ u.1 + u.2) (F.signs i)).trans hd

include hs in
theorem upper (F : ClassicalGroup.Family A U R s xs q) :
    Appears (F.S i).sig A.sig U.sig xs.sum (kappa s xs.sum (q.1+q.2)) :=
  .inl ⟨F.split hs (Submodule.zero_mem _) i,size hs i F⟩

include hs hc i in
theorem lower :
    Appears (Z.H j).sig A.sig U.sig xs.sum (kappa s xs.sum (q.1+q.2)) := by
  have he := size hs i F
  exact .inr ⟨_,F.split hs (Submodule.zero_mem _) i,(F.kind i).trans hc,Z.kind j,
    (Z.size j).trans he.symm,he⟩

theorem upper_kernel (F : ClassicalGroup.Family A U R s xs q) :
    (average (F.d i) (upper hs i F)).ker = relations (Symplectic.source (F.d i).ambient) :=
  kernel _ _ (F.phase i) (F.simple i)

theorem lower_nonzero :
    vector (Z.n j) ∉ (average (Z.d j) (lower Z hs i hc j)).ker :=
  detects _ _ (Z.phase j)

theorem lower_kernel (hi : Positive.Irreducible (trivialFull (Z.d j).ambient)) :
    (average (Z.d j) (lower Z hs i hc j)).ker = relations (Symplectic.source (Z.d j).ambient) :=
  kernel _ _ (Z.phase j) hi

end BMSZ.Theory.SiegelVacuum
