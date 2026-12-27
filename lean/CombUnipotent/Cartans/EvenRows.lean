import CombUnipotent.Cartans.EvenOrbits

/-! # Signature cuts and the two ordinary type D source indices -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Symbols Orbit DualPart DualPart.Weyl
variable {p q b g : ℕ} {xs : DualPart} {s : Analysis.Kind}

theorem total (h : DualOrbit xs (root s)) (hz : Form xs s (p,q))
    (hs : oddDimension (root s) = 0) :
    p+q = 2*(rankB xs s + rankG xs s) := by
  have hd := form_split h hz
  rw [← rankG_eq h,hs,← rankB_eq h] at hd
  dsimp only at hd
  omega

theorem fits (z : Label b g p q) : b ≤ p ∧ b ≤ q := by
  have := z.bad
  have := z.pos
  have := z.neg
  constructor <;> omega

theorem excluded (h : DualOrbit xs (root s)) (hf : ¬Fits xs s (p,q))
    (e : Orders (AxisB xs s) (AxisG xs s) p q) : IsEmpty (All e) := by
  refine ⟨fun x ↦ hf ?_⟩
  unfold Fits
  rw [← rankB_eq h]
  exact fits (read x)

theorem bad_rank (u l : ℕ) : (BadD u l).rank = 2*u+l := badC_rank u l

theorem good_rank (t s r c d : ℕ) : (GoodD t s r c d).rank = 2*t+c+d+(s+r) := by
  have h := inducing_rank (C := .same false) (R := .same false) (t,(s,r),(c,d))
  change (GoodD t s r c d).rank = 2*t+(s+r)+(c+d) at h
  omega

theorem signature_D (t s r c d : ℕ) :
    classicalSign .D (t,(s,r),(c,d)) = (2*t+(c+d)+2*r,2*t+(c+d)+2*s) := rfl

def row (z : Label b g p q) : SourceIndex .D (p-b,q-b) :=
  ((z.u,(),z.l), ⟨(z.t,(z.s,z.r),(z.c,z.d)),by
    have := z.bad
    have := z.pos
    have := z.neg
    rw [signature_D]
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)⟩)

theorem row_rank (z : Label b g p q) : (badSource .D (row z).1).rank = b :=
  (bad_rank _ _).trans z.bad

abbrev Active (b p q : ℕ) := {z : SourceIndex .D (p-b,q-b) // (badSource .D z.1).rank = b}

def indices (ht : p+q = 2*(b+g)) (hf : b ≤ p ∧ b ≤ q) : Label b g p q ≃ Active b p q where
  toFun z := ⟨row z,row_rank z⟩
  invFun x := by
    obtain ⟨⟨⟨u,_,l⟩,⟨⟨t,⟨s,r⟩,c,d⟩,he⟩⟩,hb⟩ := x
    change ℕ at l
    have h : 2*u+l = b := (bad_rank u l).symm.trans hb
    rw [signature_D,Prod.mk.injEq] at he
    exact ⟨t,u,c,d,l,s,r,h,by omega,by omega,by omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

end BMSZ.Counting.CartanD
