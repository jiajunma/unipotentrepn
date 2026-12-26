import CombUnipotent.Continuation.Edges
import CombUnipotent.Continuation.Counting

/-! # Classical two-sided families and sign twist -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable [Finite G] {J L Ω : Type} [Fintype L] [PartialOrder Ω]
  {r : J → G} {χ : G →* ℂ} {S : Resolution G L}

/-- Classical inputs from Lusztig and the separation theorem for
special representations. In classical type sign preserves specialness.
The induced order on two-sided families is a partial order. -/
structure Families (S : Resolution G L) (r : J → G) (χ : G →* ℂ)
    (Ω : Type) [PartialOrder Ω] where
  quadratic (g : G) : χ g * χ g = 1
  sign : L → L
  act (l : L) : (S.action (sign l)).Equiv (twist χ (S.action l))
  twice : Function.Involutive sign
  special : L → Prop
  stable (l : L) : special l → special (sign l)
  distinguish (l m : L) : special l → special m →
    tau r χ (S.action l) = tau r χ (S.action m) → l = m
  family : L → Ω
  reverse_order (l m : L) : family l ≤ family m → family (sign m) ≤ family (sign l)

namespace Families
variable (F : Families S r χ Ω)

theorem dual (l : L) :
    tau r χ (S.action (F.sign l)) = (·ᶜ) ⁻¹' tau r χ (S.action l) :=
  lem_4_21 r χ F.quadratic (F.act l)

theorem prop_3_38 (l : L) (h : F.special l) :
    ∃! m, F.special m ∧ tau r χ (S.action m) = (·ᶜ) ⁻¹' tau r χ (S.action l) := by
  refine ⟨F.sign l,⟨F.stable l h,F.dual l⟩,?_⟩
  rintro m ⟨hm,he⟩
  exact F.distinguish m _ hm (F.stable l h) (he.trans (F.dual l).symm)

def familyEquiv (l : L) :
    {i // F.family i = F.family l} ≃ {i // F.family i = F.family (F.sign l)} := by
  have hf : ∀ a b, F.family a = F.family b → F.family (F.sign a) = F.family (F.sign b) :=
    fun a b e ↦ le_antisymm (F.reverse_order _ _ e.ge) (F.reverse_order _ _ e.le)
  exact {
    toFun := fun i ↦ ⟨F.sign i.val,hf _ _ i.prop⟩
    invFun := fun i ↦ ⟨F.sign i.val,(hf _ _ i.prop).trans (congrArg F.family (F.twice _))⟩
    left_inv := fun i ↦ Subtype.ext (F.twice i.val)
    right_inv := fun i ↦ Subtype.ext (F.twice i.val) }

variable [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {σ : Representation ℂ G W}

theorem mult_dual (e : σ.Equiv (twist χ ρ)) (l : L) :
    S.mult σ (F.sign l) = S.mult ρ l := by
  apply Nat.cast_injective (R := ℂ)
  rw [Resolution.mult,Resolution.mult,mean_hom,mean_hom,char_iso e,char_iso (F.act l)]
  apply congrArg mean
  funext g
  rw [char_twist,char_twist,mul_mul_mul_comm,← map_mul,mul_inv_cancel,map_one,one_mul]

/-- The two one-sided bounds in the proof of (4.17) and (4.18). -/
def Bounds (ρ : Representation ℂ G V) (a : L) : Prop :=
  ∀ l, S.mult ρ l ≠ 0 → F.family a ≤ F.family l

def Attached (ρ : Representation ℂ G V) (a : L) : Prop :=
  F.special a ∧ F.Bounds ρ a ∧ tau r χ ρ = tau r χ (S.action a)

theorem thm_4_23 {a b : L} (e : σ.Equiv (twist χ ρ)) (ha : F.Attached ρ a)
    (hb : F.Attached σ b) (l : L) (hl : S.mult ρ l ≠ 0) :
    F.family l = F.family a := by
  have hd := lem_4_21 r χ F.quadratic e
  rw [ha.2.2,hb.2.2] at hd
  have hba : b = F.sign a :=
    F.distinguish b _ hb.1 (F.stable a ha.1) (hd.trans (F.dual a).symm)
  have hk : F.family b ≤ F.family (F.sign l) :=
    hb.2.1 _ (by rw [F.mult_dual e]; exact hl)
  have hu := F.reverse_order _ _ hk
  rw [hba,F.twice,F.twice] at hu
  exact le_antisymm hu (ha.2.1 l hl)

end Families

end BMSZ.Counting.Continuation
