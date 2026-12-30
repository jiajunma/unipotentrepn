import CombUnipotent.Howe.CenterAtStage

/-!
# JAMS Lemma 10.7 for one placed oscillator

The two group charts and the vacuum lines determine a frame.
There is no initial choice of an action of either center on the
oscillator. The conclusion applies to the full lift with both twists.
-/

noncomputable section
namespace BMSZ.Theory.RowCoordinates
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Symplectic
open Analysis.SectionTen.InductionStep.ClassicalGroup
open Analysis.RootDensity GoodOscillator Paper.Howe
open scoped Classical
attribute [local instance] Two.model_poly GoodOscillator.separates

variable {S A : Stage} {x : ℕ} {X : Smooth A} {t : Theta S X x}

/-- Construct the central data before testing the source character. -/
theorem central (a : RowCoordinates t) : Nonempty t.Central := by
  obtain ⟨v,_,_⟩ := a.target
  obtain ⟨u,h,_⟩ := a.source
  obtain ⟨m,n,e⟩ := a.lines
  let P : SchrödingerPair S.toClassicalGroup A.toClassicalGroup :=
    ⟨m,n,t.descent.dual,t.l,t.Ω,t.pair,e⟩
  let r : RowFrame t :=
    ⟨⟨v.cover.finite⟩,v.action (weak_left P),u.action (weak_right P),
      v.compatible (weak_left P) S.add,u.compatible (weak_right P) A.add,
      u.antipode,h.transpose⟩
  obtain ⟨c⟩ := a.transfer r
  exact ⟨r.w,r.w',r.left,r.right,r.op,r.transpose,c⟩

/-- The source need not be simple. The full lift may be zero. -/
theorem lemma_10_7 (a : RowCoordinates t)
    (h : Infinitesimal X.d A.center.incl (A.center.character A.rows)) :
    Infinitesimal t.rep.d S.center.incl (S.center.character S.rows) := by
  obtain ⟨c⟩ := a.central
  exact t.central c h

end BMSZ.Theory.RowCoordinates
