import CombUnipotent.Cartans.PairCharts

/-! # The unlabelled quaternionic Cartan sources in Weyl coordinates -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {c d : Component} {P : YoungDiagram} {q : Pair}
  (hp : Ranked c (P,P)) (hf : c.b.full = false) (u : Bool)

/-- Induction through the full signed first factor, followed by
restriction along the product of the two integral inclusions. -/
def symplecticTrace (hg : d.b.full = true) (S : Source) :
    factorGroup c × factorGroup d → ℂ :=
  if h : d.S.rank = S.rank then
    let φ := (even (Letters P.card)).subtype.prodMap (MonoidHom.id (SignedPerm S.K))
    let B := outer (pairedInduction P.card) (ind S.incl (characterLine S.χ))
    let e := (halfEquiv hp hf u).prodCongr
      (fullEquiv (S := S) hg (Fintype.equivOfCardEq h))
    fun g ↦ (ind φ B).character (φ (e g))
  else 0

/-- Type D* uses the simultaneous parity subgroup. The term still
depends on the orientation of the bad coordinates in pure rank. -/
def orthogonalTrace (hg : d.b.full = false) (t a : ℕ) :
    factorGroup c × factorGroup d → ℂ :=
  if h : d.S.rank = (dSource t a).rank then
    let φ := bothEven (Letters P.card) (dSource t a).K
    let B := outer (pairedInduction P.card) (dInduction t a)
    let e := (halfEquiv hp hf u).prodCongr
      (offEquiv (S := dSource t a) hg (Fintype.equivOfCardEq h))
    fun g ↦ (ind φ B).character (φ (e g))
  else 0

theorem symplectic_match (hq : Ranked d q) (hg : d.b.full = true) (i j : Branch) (S : Source) :
    Matches (item hp hq u false i j) (symplecticTrace hp hf u hg S)
      (symplectic (part P) i q.1 q.2 S) := by
  unfold symplectic
  split
  · next hs =>
    have he := hq.symm.trans hs
    let e : d.I ≃ S.K := Fintype.equivOfCardEq he
    refine ⟨(halfEquiv hp hf u).prodCongr (fullEquiv (S := S) hg e),?_,?_⟩
    · intro g
      rw [symplecticTrace,dite_eq_left he]
      rfl
    · rintro ⟨x,y⟩
      exact (char_outer _ _ x y).trans ((congrArg₂ (· * ·) (half_label hp hf u i x)
        (chart_label (u := false) (a := j) hq (by simp [Split,hg]) hs e y)).trans
          (char_outer (chosen (part P) i) (Wreath.label (S.chart hs) (part q.1) (part q.2))
            (halfEquiv hp hf u x) (rename e y.val)).symm)
  · next hn =>
    intro g
    rw [symplecticTrace,dite_eq_right (show d.S.rank ≠ S.rank from fun h ↦ hn (hq.trans h))]
    rfl

theorem orthogonal_match (hq : Ranked d q) (hg : d.b.full = false) (hn : ¬Split d q)
    (i j : Branch) (t a : ℕ) :
    Matches (item hp hq u false i j) (orthogonalTrace hp hf u hg t a)
      (orthogonal (part P) i q.1 q.2 t a) := by
  unfold orthogonal
  split
  · next hs =>
    have he := hq.symm.trans hs
    let e : d.I ≃ (dSource t a).K := Fintype.equivOfCardEq he
    let f := offEquiv (S := dSource t a) hg e
    refine ⟨(halfEquiv hp hf u).prodCongr f,?_,?_⟩
    · intro g
      rw [orthogonalTrace,dite_eq_left he]
      rfl
    · rintro ⟨x,y⟩
      exact (char_outer _ _ x y).trans ((congrArg₂ (· * ·) (half_label hp hf u i x)
        (chart_label (u := false) (a := j) hq hn hs e y)).trans
          (char_outer (chosen (part P) i)
            (down (Wreath.label ((dSource t a).chart hs) (part q.1) (part q.2)))
            (halfEquiv hp hf u x) (f y)).symm)
  · next hh =>
    intro g
    rw [orthogonalTrace,dite_eq_right
      (show d.S.rank ≠ (dSource t a).rank from fun h ↦ hh (hq.trans h))]
    rfl

end BMSZ.Counting.Cartans
