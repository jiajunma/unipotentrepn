import CombUnipotent.Howe.GradedMark

/-!
# Reading the real compact lifts of an algebraic module

Use the common row normalization to read the real compact subgroup,
even when the pair module itself belongs to a different exponent.
Identify its entire complex extension on the cover used for a lift.
-/

noncomputable section
namespace BMSZ.AC
open Module Orbit Orbit.MYD ClassicalSpace ClassicalSpace.PolarOrbit _root_.ILS
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized Cayley.KS
open Cycle Cycle.Stabilizer BMSZ.Howe.SmoothTower
open scoped Classical Fibres

variable {S : ClassicalGroup} {xs : DualPart} {w : MarkedCycle} {d : S.CoverData}
  {E X : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup X] [Module ℂ X]
  {π : S.G →* (E →L[ℂ] E)} {j : X →ₗ[ℂ] E} {n : ℤ}
  {M : HC (SquareRoot.cover S.space S.sig.kind n) X}

theorem row_covers (d : S.CoverData) :
    Covers (rowCover S) (ClassicalLift.compactLift d.standard.line) :=
  FamilyBounds.covers d.standard.line _

def HC.Recorded (d : S.CoverData) {s : Cover (ClassicalLift.Points S) S.space}
    (M : HC s X) (xs : DualPart) (w : MarkedCycle) : Prop :=
  ∃ F : HC.Filtration M,
    GradedMark (row_covers d) xs (F.good.graded ∘ ClassicalLift.compactLift d.standard.line) w

theorem RealizesFinite.recorded {M : HC (rowCover S) X} (hj : RealizesFinite d π M j)
    (hπ : CasselmanWallach d π) (hw : (FamilyBounds.lines d xs).has π w) :
    M.Recorded d xs w := by
  have := hπ.poly
  have := hπ.separated
  have := separating (X := E)
  obtain ⟨h,F,f,hf,hc⟩ := marked_at_row hw
  obtain ⟨U,m,_,hb,hk⟩ := hj.finite_filtration f (row_classical S)
  have hv : GradedMark (row_covers d) xs f.compact w := ⟨h,hf,hc⟩
  let e := LinearEquiv.ofBijective m.induced hb
  refine ⟨U,hv.equiv e.symm ?_⟩
  intro k x
  apply e.injective
  rw [e.apply_symm_apply]
  exact ((hk k (e.symm x)).trans (congrArg (f.compact k) (e.apply_symm_apply x))).symm

theorem HC.Filtration.complex_mark (F : HC.Filtration M)
    (hs : ClassicalCover (SquareRoot.cover S.space S.sig.kind n))
    (hn : Normal (SquareRoot.cover S.space S.sig.kind n) (SquareRoot.root S.space S.sig.kind))
    (hv : GradedMark (row_covers d) xs
      (F.good.graded ∘ ClassicalLift.compactLift d.standard.line) w) :
    let hρ := FamilyBounds.covers d.standard.line n
    (M.compatible F.good F.agrees).Algebraic ∧
      GradedMark hρ xs (F.good.graded ∘ ClassicalLift.compactLift d.standard.line) w := by
  have h := hv.normalize (t := SquareRoot.cover S.space S.sig.kind n)
    (row_normal S) (row_correction S) rfl hn hs.vacuum_correction
    (FamilyBounds.covers d.standard.line n)
  obtain ⟨_,_,v,he,a,ha⟩ := Cycle.valid_iff.mp h.2.1
  have eq : v = F.good.graded := by
    have h' := Rational.intertwines (r := Affine.rep a) (t := Affine.rep (M.compatible F.good F.agrees))
      (Joint.rational_of_algebraic ha) (M.regular F.good) hs.sheets
      (LinearMap.id : F.levels.Gr →ₗ[ℂ] F.levels.Gr) (by
        intro g x
        obtain ⟨k,hk⟩ := lift_onto d n g
        rw [← hk]
        exact DFunLike.congr_fun (congrFun he k) x)
    exact funext fun g ↦ AddMonoidHom.ext (h' g)
  subst v
  exact ⟨ha,h⟩

theorem HC.Recorded.marks {M : HC (rowCover S) X}
    (h : M.Recorded d xs w) (U : HC.Filtration M) : U.Marks xs w := by
  obtain ⟨F,hf⟩ := h
  obtain ⟨ha,hc⟩ := F.complex_mark (row_classical S) (row_normal S) hf
  obtain ⟨hv,he⟩ := Mixed.compact_reading (row_covers d) ha hc.2.1
  have hp := ((Mixed.domain _ _ _).mp hv).2.1
  obtain ⟨_,_,hu,hu'⟩ := Mixed.independent M F.good U.good F.agrees U.agrees hp
  refine ⟨hu,?_⟩
  rw [← hu',he]
  exact hc.2.2

end BMSZ.AC
