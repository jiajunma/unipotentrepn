import CombUnipotent.Cartans.SpLines

/-! # The rank and balanced signature cuts in the symplectic source lists -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

open Cartans Orbit

variable {b g : ℕ}

theorem badC_rank (u l : ℕ) : (BadC u l).rank = 2*u+l := by
  change ((Source.paired u).ordinaryBlock false l).rank = _
  simp [two_mul]

theorem goodC_rank (t k c d : ℕ) : (GoodC t k c d).rank = 2*t+c+d+k := by
  change ((((Source.paired t).ordinaryBlock true k).append false false c).append false false d).rank = _
  simp
  omega

theorem badM_rank (t c d : ℕ) : (BadM t c d).rank = 2*t+c+d := CartanB.bad_rank t c d

theorem goodM_rank (u k l : ℕ) : (GoodM u k l).rank = 2*u+l+k := by
  change (((Source.paired u).ordinaryBlock true k).ordinaryBlock false l).rank = _
  simp
  omega

theorem signature_C (t k c d : ℕ) :
    classicalSign .C (t,k,(c,d)) = (g,g) ↔ 2*t+c+d+k = g := by
  change ((GoodC t k c d).rank,(GoodC t k c d).rank) = _ ↔ _
  simp [goodC_rank]

theorem signature_M (u k l : ℕ) :
    classicalSign .M (u,k,l) = (g,g) ↔ 2*u+l+k = g := by
  change ((GoodM u k l).rank,(GoodM u k l).rank) = _ ↔ _
  simp [goodM_rank]

def rowC (z : Label false b g) : SourceIndex .C (g,g) :=
  ((z.u,(),z.l),⟨(z.t,z.k,(z.c,z.d)),(signature_C ..).mpr z.good⟩)

def rowM (z : Label true b g) : SourceIndex .M (g,g) :=
  ((z.t,(),(z.c,z.d)),⟨(z.u,z.k,z.l),(signature_M ..).mpr z.good⟩)

theorem rank_rowC (z : Label false b g) : (badSource .C (rowC z).1).rank = b :=
  (badC_rank z.u z.l).trans z.bad

theorem rank_rowM (z : Label true b g) : (badSource .M (rowM z).1).rank = b :=
  (badM_rank z.t z.c z.d).trans z.bad

abbrev ActiveC (b g : ℕ) := {z : SourceIndex .C (g,g) // (badSource .C z.1).rank = b}

abbrev ActiveM (b g : ℕ) := {z : SourceIndex .M (g,g) // (badSource .M z.1).rank = b}

def indicesC (b g : ℕ) : Label false b g ≃ ActiveC b g where
  toFun z := ⟨rowC z,rank_rowC z⟩
  invFun x := ⟨x.val.2.val.1,x.val.1.1,x.val.2.val.2.2.1,x.val.2.val.2.2.2,
    x.val.1.2.2,x.val.2.val.2.1,
    (badC_rank x.val.1.1 x.val.1.2.2).symm.trans x.property,
    (signature_C x.val.2.val.1 x.val.2.val.2.1 x.val.2.val.2.2.1 x.val.2.val.2.2.2).mp
      x.val.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def indicesM (b g : ℕ) : Label true b g ≃ ActiveM b g where
  toFun z := ⟨rowM z,rank_rowM z⟩
  invFun x := ⟨x.val.1.1,x.val.2.val.1,x.val.1.2.2.1,x.val.1.2.2.2,
    x.val.2.val.2.2,x.val.2.val.2.1,
    (badM_rank x.val.1.1 x.val.1.2.2.1 x.val.1.2.2.2).symm.trans x.property,
    (signature_M x.val.2.val.1 x.val.2.val.2.1 x.val.2.val.2.2).mp x.val.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end BMSZ.Counting.CartanSp
