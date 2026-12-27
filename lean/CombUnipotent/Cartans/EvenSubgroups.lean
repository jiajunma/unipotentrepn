import CombUnipotent.Cartans.EvenTrace
import CombUnipotent.Cartans.RealOrbits

/-! # Decomposition of an orbit table under a subgroup of the cross-action group -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans
namespace BiOrbit

variable {W : Type} [Group W] (J K : Subgroup W)

def relation : Setoid W where
  r a b := ∃ j ∈ J, ∃ k ∈ K, b = j * a * k
  iseqv := by
    constructor
    · intro a
      exact ⟨1,J.one_mem,1,K.one_mem,by simp⟩
    · rintro a b ⟨j,hj,k,hk,rfl⟩
      exact ⟨j⁻¹,J.inv_mem hj,k⁻¹,K.inv_mem hk,by group⟩
    · rintro a b c ⟨j,hj,k,hk,rfl⟩ ⟨u,hu,v,hv,rfl⟩
      exact ⟨u*j,J.mul_mem hu hj,k*v,K.mul_mem hk hv,by simp [mul_assoc]⟩

abbrev Quotient := _root_.Quotient (relation J K)

abbrev mk (a : W) : Quotient J K := _root_.Quotient.mk _ a

variable {J K}

theorem eq {a b : W} : mk J K a = mk J K b ↔ ∃ j ∈ J, ∃ k ∈ K, b = j * a * k :=
  _root_.Quotient.eq

theorem out_eq' (z : Quotient J K) : mk J K z.out = z := _root_.Quotient.out_eq _

end BiOrbit

namespace Restriction
variable {G : Type} [Group G] (T : OrbitTable G) (J : Subgroup T.ambient)

/-- The genuine subgroup orbits in one enlarged orbit are the double cosets. -/
abbrev Piece (c : T.C) := BiOrbit.Quotient J (T.stab c)

instance (c : T.C) : Finite (Piece T J c) :=
  Finite.of_surjective (BiOrbit.mk J (T.stab c)) (fun x ↦ ⟨x.out,BiOrbit.out_eq' x⟩)

@[instance_reducible] def finite (c : T.C) : Fintype (Piece T J c) := Fintype.ofFinite _

variable {T J} {c : T.C} (z : Piece T J c)

def reverse : J →* T.ambient :=
  (MulAut.conj z.out⁻¹).toMonoidHom.comp J.subtype

def little : Subgroup J := (T.stab c).comap (reverse z)

def lift : little z →* T.stab c :=
  (reverse z).subgroupComap (T.stab c)

theorem lift_eq (k : little z) : z.out * (lift z k).val = k.val.val * z.out := by
  change z.out * (z.out⁻¹ * k.val.val * z.out⁻¹⁻¹) = _
  rw [inv_inv,← mul_assoc,mul_inv_cancel_left]

variable (T J) (h : ∀ g, T.incl g ∈ J)

def restricted : OrbitTable G where
  ambient := J
  incl := T.incl.codRestrict J h
  inj := fun _ _ he ↦ T.inj (congrArg Subtype.val he)
  C := Σ c, Piece T J c
  index := by
    letI := finite T J
    exact inferInstanceAs (Fintype (Σ c, Piece T J c))
  stab z := little z.2
  sign z := (T.sign z.1).comp (lift z.2)
  quadratic z x := T.quadratic z.1 _

def chart (c : T.C) (z : Piece T J c) :
    ((restricted T J h).row ⟨c,z⟩).line.Chart (T.row c).line where
  map := J.subtype
  base := z.out
  lift := lift z
  square := lift_eq z
  full v k hv := by
    change z.out * k.val = v.val * z.out at hv
    have he : reverse z v = k.val := by
      change z.out⁻¹ * v.val * z.out⁻¹⁻¹ = _
      rw [inv_inv,mul_assoc,← hv,inv_mul_cancel_left]
    exact ⟨⟨v,show reverse z v ∈ T.stab c by rw [he]; exact k.property⟩,rfl⟩
  signs _ := rfl

def partition (c : T.C) :
    DoubleCosets id (fun z : Piece T J c ↦ (restricted T J h).row ⟨c,z⟩) (T.row c) where
  chart := chart T J h c
  square _ _ := rfl
  apart z t u v k he := by
    change u.val * z.out * k.val = v.val * t.out at he
    rw [← BiOrbit.out_eq' z,← BiOrbit.out_eq' t,BiOrbit.eq]
    refine ⟨v.val⁻¹ * u.val,J.mul_mem (J.inv_mem v.prop) u.prop,k.val,k.prop,?_⟩
    rw [mul_assoc v.val⁻¹,mul_assoc v.val⁻¹,he,inv_mul_cancel_left]
  cover w := by
    let z := BiOrbit.mk J (T.stab c) w
    obtain ⟨u,hu,k,hk,he⟩ := BiOrbit.eq.mp (BiOrbit.out_eq' z)
    exact ⟨z,⟨u,hu⟩,⟨k,hk⟩,he.symm⟩

theorem character (c : T.C) (g : G) :
    let _ := finite T J c
    (∑ z : Piece T J c, (restricted T J h).term ⟨c,z⟩ g) = T.term c g :=
  let _ := finite T J c
  (partition T J h c).character g

end Restriction

end BMSZ.Counting.CartanD
