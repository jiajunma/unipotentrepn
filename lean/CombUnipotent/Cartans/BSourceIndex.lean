import CombUnipotent.Cartans.BCharacter
import CombUnipotent.Cartans.IntegralList

/-! # Correct ranks and signatures for the actual type B source list -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Cartans Orbit

variable {p q b g : ℕ}

theorem bad_rank (t c d : ℕ) : (bad t c d).rank = 2*t+c+d := by
  change (((Source.paired t).append false false c).append false false d).rank = _
  simp [two_mul]

theorem good_rank (u l s r : ℕ) : (good u l s r).rank = 2*u+l+s+r := by
  change ((((Source.paired u).ordinaryBlock false l).append true true s).append true true r).rank = _
  simp [two_mul]

abbrev GoodSizes := ℕ × (ℕ × ℕ) × ℕ

abbrev GoodTerm (p q : ℕ) :=
  {z : GoodSizes // classicalSign .Bplus z = (p,q)} ⊕
  {z : GoodSizes // classicalSign .Bminus z = (p,q)}

namespace GoodTerm

def sizes (z : GoodTerm p q) : GoodSizes := z.elim Subtype.val Subtype.val

theorem plus_iff (z : GoodSizes) :
    classicalSign .Bplus z = (p,q) ↔
      2*z.1 + z.2.2 + 2*z.2.1.2 + 1 = p ∧ 2*z.1 + z.2.2 + 2*z.2.1.1 = q := by
  simp [classicalSign,pairLengths,columns,rows,Layout.amount]

theorem minus_iff (z : GoodSizes) :
    classicalSign .Bminus z = (p,q) ↔
      2*z.1 + z.2.2 + 2*z.2.1.2 = p ∧ 2*z.1 + z.2.2 + 2*z.2.1.1 + 1 = q := by
  simp [classicalSign,pairLengths,columns,rows,Layout.amount]

theorem one_label (z : GoodTerm p q) :
    classicalSign .Bplus (sizes z) = (p,q) ∨ classicalSign .Bminus (sizes z) = (p,q) := by
  rcases z with z|z
  · exact Or.inl z.property
  · exact Or.inr z.property

theorem sizes_injective : Function.Injective (sizes (p := p) (q := q)) := by
  rintro (⟨x,hx⟩|⟨x,hx⟩) (⟨y,hy⟩|⟨y,hy⟩) h <;> change x = y at h <;> subst y
  · rfl
  · rw [plus_iff] at hx
    rw [minus_iff] at hy
    omega
  · rw [minus_iff] at hx
    rw [plus_iff] at hy
    omega
  · rfl

def index (z : GoodTerm p q) : GoodIndex p q := by
  have h := one_label z
  rw [plus_iff,minus_iff] at h
  exact ⟨(sizes z).1,(sizes z).2.2,(sizes z).2.1.2,(sizes z).2.1.1,by omega,by omega⟩

def parameters (hn : p+q = 2*g+1) : GoodTerm p q ≃ GoodIndex p q := by
  refine Equiv.ofBijective index ⟨?_,?_⟩
  · intro z w h
    apply sizes_injective
    exact Prod.ext (congrArg GoodIndex.t h) (Prod.ext
      (Prod.ext (congrArg GoodIndex.s h) (congrArg GoodIndex.r h)) (congrArg GoodIndex.a h))
  · intro u
    have he := (B_constraints u.t u.a u.s u.r p q g hn).mp
      ⟨u.pos.1,u.pos.2,u.neg.1,u.neg.2⟩
    rcases he.2 with hp|hm
    · exact ⟨.inl ⟨_,hp⟩,rfl⟩
    · exact ⟨.inr ⟨_,hm⟩,rfl⟩

theorem rank (z : GoodTerm p q) (hn : p+q = 2*g+1) : (bSource (sizes z)).rank = g := by
  have he := (label_iff (index z) hn).1
  change (good (sizes z).1 (sizes z).2.2 (sizes z).2.1.1 (sizes z).2.1.2).rank = _
  rw [good_rank]
  change 2 * (index z).t + (index z).a + (index z).s + (index z).r = _
  omega

end GoodTerm

/-- The rank cut on the bad term. The signature fixes the good rank. -/
abbrev Listed (p q b : ℕ) :=
  {z : SourceIndex .B (p,q) // (badSource .B z.1).rank = b}

def listed (hn : p+q = 2*g+1) : Listed p q b ≃ BadIndex b × GoodIndex p q :=
  let e := GoodTerm.parameters hn
  { toFun := fun z ↦
      (⟨z.val.1.1,z.val.1.2.2.1,z.val.1.2.2.2,
        (bad_rank _ _ _).symm.trans z.property⟩,e z.val.2)
    invFun := fun z ↦ ⟨((z.1.t,(),(z.1.c,z.1.d)),e.symm z.2),
      (bad_rank _ _ _).trans z.1.size⟩
    left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl (e.symm_apply_apply _))
    right_inv := fun _ ↦ Prod.ext rfl (e.apply_symm_apply _)
  }

end BMSZ.Counting.CartanB
