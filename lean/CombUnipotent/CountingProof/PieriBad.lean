import CombUnipotent.CountingProof.CartanB

/-! # The common initial diagram in the bad factor of Proposition 8.6 -/

namespace BMSZ.Counting.Pieri
open LayerCuts Bad
open Analysis (Kind)
open Orbit (DualOrbit)

variable {xs : DualPart} {P Q : YoungDiagram} {c d : Bool} {s : Kind} {f g : DRCSymbol → Prop}

def onlyCD (c d : Bool) : DRCSymbol → Prop
  | .dot => True
  | .s | .r => False
  | .c => c
  | .d => d

abbrev Legal (P : YoungDiagram) (f : DRCSymbol → Prop) := {t : Chain P // t.Allows f}

def twoSides :
    Path P Q f g ≃ {t : Legal P f × Legal Q g // t.1.val.dot = t.2.val.dot} where
  toFun t := ⟨(⟨t.left,t.leftOK⟩,⟨t.right,t.rightOK⟩),t.base⟩
  invFun t := ⟨t.val.1.val,t.val.2.val,t.prop,t.val.1.prop,t.val.2.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

def toLevels (t : Legal P (onlyCD c d)) : Levels P c d where
  z := t.val.dot.colLen
  u := t.val.c.colLen
  downZ _ _ h := t.val.dot.colLen_anti _ _ h
  downU _ _ h := t.val.c.colLen_anti _ _ h
  col j := by
    obtain ⟨hs,hr,hc,hd⟩ := t.prop
    have he : t.val.r = t.val.dot := (hr id).trans (hs id)
    have ht := t.val.addC j
    rw [he] at ht
    have hh := t.val.addD j
    refine ⟨ht.1,?_,hh.1,?_⟩
    · by_cases hh : c = true
      · simpa [hh] using ht.2
      · rw [hc hh,he]
        exact Nat.le_add_right _ _
    · by_cases hd' : d = true
      · simpa [hd'] using hh.2
      · have hp := congrArg (fun U : YoungDiagram ↦ U.colLen j) (hd hd')
        exact hp.le.trans (Nat.le_add_right _ _)

def rowPath (a : Levels P c d) : Legal P (onlyCD c d) := by
  refine ⟨Build.chain a.valid,?_⟩
  rw [Chain.allows_iff,Build.read_chain]
  refine ⟨fun _ ↦ rfl,fun _ ↦ rfl,?_,?_⟩
  · intro h
    have hf : c = false := Bool.eq_false_iff.mpr h
    funext j
    change a.u j = a.z j
    have := a.col j
    simp only [hf,Bool.toNat_false] at this
    omega
  · intro h
    have hf : d = false := Bool.eq_false_iff.mpr h
    funext j
    change P.colLen j = a.u j
    have := a.col j
    simp only [hf,Bool.toNat_false] at this
    omega

theorem rowPath_read (a : Levels P c d) : (rowPath a).val.read = a.cuts := Build.read_chain a.valid

def shortChain (P : YoungDiagram) (c d : Bool) :
    Levels P c d ≃ Legal P (onlyCD c d) where
  toFun := rowPath
  invFun := toLevels
  left_inv a := Levels.ext (congrArg Cuts.z (rowPath_read a)) (congrArg Cuts.c (rowPath_read a))
  right_inv t := by
    apply Subtype.ext
    apply Chain.read_inj
    rw [rowPath_read]
    have hs := t.prop.1 id
    have hr := t.prop.2.1 id
    exact Cuts.ext rfl (congrArg YoungDiagram.colLen hs.symm)
      (congrArg YoungDiagram.colLen (hr.trans hs).symm) rfl

def inkPath (P : YoungDiagram) (c d : Bool) :
    Ink P c d ≃ Legal P (onlyCD c d) :=
  (inkEquiv _ _ _).trans (shortChain _ _ _)

theorem ink_base (a : Ink P c d) :
    (inkPath P c d a).val.dot.colLen = a.read.z := congrArg Cuts.z (rowPath_read a.read)

abbrev BadPath (P : YoungDiagram) (s : Kind) :=
  Path (half P true) (half P false) (onlyCD (Bad.odd s) (free s)) (onlyCD (rightC s) false)

/-- The single σ in (8.16) becomes exactly the common dot set. -/
def badEquiv (P : YoungDiagram) (s : Kind) : Paint P s ≃ BadPath P s :=
  (Equiv.subtypeEquiv (Equiv.prodCongr (inkPath _ _ _) (inkPath _ _ _))
    (p := Common) (q := fun t ↦ t.1.val.dot = t.2.val.dot) fun t ↦ by
      rw [common_iff,← Chain.col_inj.eq_iff]
      exact (congrArg₂ Eq (ink_base t.1) (ink_base t.2)).symm.to_iff).trans twoSides.symm

theorem card_badPath (h : DualOrbit xs (root s)) :
    Nat.card (BadPath (badDiagram h) s) = glProduct (bad xs s) s := by
  rw [Nat.card_congr (badEquiv _ _).symm]
  have he := lemma_9_2 h.gl_sorted (valid_gl h)
  exact he.1.trans (he.2.trans (glProduct_eq h.gl_sorted (fun _ hk ↦ (h.gl _ hk).1) s).symm)

end BMSZ.Counting.Pieri
