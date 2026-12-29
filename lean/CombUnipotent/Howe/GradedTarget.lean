import CombUnipotent.Howe.RecordedRow

/-!
# From the target stabilizer group to the real compact lift

The target of the filtered comparison carries the inverse vacuum.
Use its existing algebraic action to return to the row normalization,
then restrict along the actual compact lift. The action of a realization
on the full quotient is determined pointwise.
-/

noncomputable section
namespace BMSZ.AC
open Module Orbit Orbit.MYD ClassicalSpace ClassicalSpace.PolarOrbit _root_.ILS
open Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized Cayley.KS
open Cycle Cycle.Stabilizer BMSZ.Howe.SmoothTower
open scoped Classical Fibres

variable {S : ClassicalGroup} {xs : DualPart} {w : MarkedCycle}
  {s : Cover (ClassicalLift.Points S) S.space}
  {N : Type} [AddCommGroup N] [Module (Poly S.V) N] [Module ℂ N]
  [IsScalarTower ℂ (Poly S.V) N]
  {z : ClassicalLift.Points S → N →+ N}

theorem GradedMark.to_row (h : GradedMark (covers_id s) xs z w)
    (e : s.rep = (rowCover S).rep) (hn : Normal s (SquareRoot.root S.space S.sig.kind))
    (hc : Correction s (SquareRoot.root S.space S.sig.kind)) (d : S.CoverData) :
    GradedMark (row_covers d) xs (z ∘ ClassicalLift.compactLift d.standard.line) w := by
  obtain ⟨_,_,v,he,a,ha⟩ := Cycle.valid_iff.mp h.2.1
  have eq : v = z := he
  subst v
  exact GradedMark.change hn hc (z := z) h e (row_normal S) (row_correction S)
    (row_covers d) ha

variable {X : Type} [AddCommGroup X] [Module ℂ X]

theorem HC.record_upper {T : HC s X} (d : S.CoverData)
    (e : s.rep = (rowCover S).rep)
    (hn : Normal (dualCover s) (SquareRoot.root S.space S.sig.kind))
    (hc : Correction (dualCover s) (SquareRoot.root S.space S.sig.kind))
    {D : Layers S.V X} (hd : ∀ u, D.act u = T.D (HC.direction S.space u))
    {k : ClassicalLift.Points S → Module.End ℂ X} (hk : k = T.K) (g : Good D k)
    {Y : KGroup (dualCover s) xs} (hw : MultiplicityFree w)
    (hy : (Y,w) ∈ paired (dualCover s) (orbitRanks S.space xs) S.sig.kind
      (SquareRoot.root S.space S.sig.kind))
    (hv : (classes (dualCover s) xs).valid g.graded)
    (hb : (classes (dualCover s) xs).value g.graded ≤ Y) :
    ∃ u, T.Recorded d xs u ∧ u ≤ w := by
  subst k
  obtain ⟨u,h,hu⟩ := GradedMark.below hn hc (covers_id _) hw hy hv hb
  exact ⟨u,⟨⟨D,g,hd⟩,h.to_row e hn hc d⟩,hu⟩

end BMSZ.AC
