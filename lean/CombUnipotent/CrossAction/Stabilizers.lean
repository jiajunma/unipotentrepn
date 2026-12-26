import CombUnipotent.CrossAction.Atlas

/-! # The full stabilizer at an oriented matched orbit -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open Cartans
variable {G I J X Y Z : Type} [Group G] [Group I] [Group J]
  {B : OrbitTable I} {P : OrbitTable J} {T : OrbitTable G}
  [MulAction B.ambient X] [MulAction P.ambient Y] [MulAction T.ambient Z]

attribute [local instance] pairAction

namespace Atlas
variable {ι : B.ambient × P.ambient →* T.ambient} {m : X × Y → Z}
  (b : Atlas B X) (p : Atlas P Y) (t : Atlas T Z)
  (F : Frames ι m)

def mover (a : B.C) (d : P.C) (x : B.stab a × P.stab d) : T.ambient :=
  shift b p t m (a,d) * ι (x.1.val,x.2.val) * (shift b p t m (a,d))⁻¹

include F in
theorem fixes (a : B.C) (d : P.C) (x : B.stab a × P.stab d) :
    mover (ι := ι) (m := m) b p t a d x ∈ T.stab (matched b p t m (a,d)) := by
  rw [t.stab,← shift_eq,mover,mul_smul,inv_smul_smul,mul_smul,← F.cross]
  change _ • m (x.1.val • b.base a,x.2.val • p.base d) = _
  rw [(b.stab a _).mp x.1.property,(p.stab d _).mp x.2.property]

def toStab (a : B.C) (d : P.C) (x : B.stab a × P.stab d) :
    T.stab (matched b p t m (a,d)) :=
  ⟨_,fixes b p t F a d x⟩

theorem stab_bijective (hi : Function.Injective ι) (h : F.Oriented) (a : B.C) (d : P.C) :
    Function.Bijective (toStab b p t F a d) := by
  constructor
  · intro x y hxy
    have e := hi (mul_left_cancel (mul_right_cancel (congrArg Subtype.val hxy)))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  · intro z
    let s := shift b p t m (a,d)
    have hz : z.val • s • m (b.base a,p.base d) = s • m (b.base a,p.base d) := by
      have hh := (t.stab _ _).mp z.property
      rw [← shift_eq] at hh
      exact hh
    have he : (s⁻¹ * z.val * s) • m (b.base a,p.base d) = m (b.base a,p.base d) := by
      rw [mul_smul,mul_smul,hz,inv_smul_smul]
    obtain ⟨⟨u,v⟩,huv⟩ := F.preserves h.1 he
    rw [← huv,← F.cross] at he
    have e := F.injective he
    have hu := (b.stab a u).mpr (congrArg Prod.fst e)
    have hv := (p.stab d v).mpr (congrArg Prod.snd e)
    refine ⟨(⟨u,hu⟩,⟨v,hv⟩),Subtype.ext ?_⟩
    change s * ι (u,v) * s⁻¹ = z.val
    rw [huv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right]

def stabilizers (hi : Function.Injective ι) (h : F.Oriented) (a : B.C) (d : P.C) :=
  Equiv.ofBijective _ (stab_bijective b p t F hi h a d)

end Atlas

end BMSZ.Counting.CrossAction
