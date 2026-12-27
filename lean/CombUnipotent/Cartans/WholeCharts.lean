import CombUnipotent.Cartans.Transport

/-! # Cartan sources before testing at any primitive subset -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

/-- A class function of the integral Weyl factor. Its only inputs are
the Cartan inducing data and the rank of the factor. -/
def sourceTrace (c : Component) (S : Source) : factorGroup c → ℂ :=
  if h : c.S.rank = S.rank then fun g ↦
    (ind S.incl (characterLine S.χ)).character (rename (Fintype.equivOfCardEq h) g.val)
  else 0

variable {c : Component} {p : Pair} {u : Bool} {a : Branch} {S : Source}

theorem sourceTrace_eq (d : c.I ≃ S.K) (g : factorGroup c) :
    sourceTrace c S g = (ind S.incl (characterLine S.χ)).character (rename d g.val) := by
  have hr : c.S.rank = S.rank := Fintype.card_congr d
  rw [sourceTrace,dite_eq_left hr]
  exact char_rename _ _ _ _

theorem absent_trace (hp : Ranked c p) (hn : ¬p.1.card + p.2.card = S.rank) :
    sourceTrace c S = 0 := dite_eq_right (fun he ↦ hn (hp.trans he))

def fullEquiv (hf : c.b.full = true) (d : c.I ≃ S.K) : factorGroup c ≃* SignedPerm S.K :=
  (MulEquiv.subgroupCongr (show factorGroup c = ⊤ by simp [factorGroup,hf])).trans
    (Subgroup.topEquiv.trans (signedCongr d))

def offEquiv (hf : c.b.full = false) (d : c.I ≃ S.K) : factorGroup c ≃* even S.K :=
  (parityEquiv hf).trans (evenCongr d)

theorem chart_label (hp : Ranked c p) (hn : ¬Split c p)
    (hs : p.1.card + p.2.card = S.rank) (d : c.I ≃ S.K) (g : factorGroup c) :
    (atomRep hp u a).character g =
      (Wreath.label (S.chart hs) (part p.1) (part p.2)).character (rename d g.val) := by
  rw [atom_ordinary hp hn]
  have he := change_character ((c.S.chart hp).trans d) (S.chart hs) (pairYoung (part p.1) (part p.2))
  exact (bi_rename (c.S.chart hp) d (pairYoung (part p.1) (part p.2)) g.val).symm.trans
    (congrFun he (rename d g.val))

theorem full_match (hp : Ranked c p) (hf : c.b.full = true) (u : Bool) (a : Branch) (S : Source) :
    Matches (atomRep hp u a) (sourceTrace c S) (full S p.1 p.2) := by
  unfold full
  split
  · next hs =>
    let d : c.I ≃ S.K := Fintype.equivOfCardEq (hp.symm.trans hs)
    exact ⟨fullEquiv hf d,sourceTrace_eq d,chart_label hp (by simp [Split,hf]) hs d⟩
  · next hn => exact fun g ↦ congrFun (absent_trace hp hn) g

theorem off_match (hp : Ranked c p) (hf : c.b.full = false) (hn : ¬Split c p)
    (u : Bool) (a : Branch) (S : Source) :
    Matches (atomRep hp u a) (sourceTrace c S) (off S p.1 p.2) := by
  unfold off
  split
  · next hs =>
    let d : c.I ≃ S.K := Fintype.equivOfCardEq (hp.symm.trans hs)
    exact ⟨offEquiv hf d,sourceTrace_eq d,chart_label hp hn hs d⟩
  · next he => exact fun g ↦ congrFun (absent_trace hp he) g

end BMSZ.Counting.Cartans
