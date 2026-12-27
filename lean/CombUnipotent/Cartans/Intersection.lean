import CombUnipotent.Cartans.DoubleCosets
import CombUnipotent.Specht.CartanMultiplicityD

/-! # Intersection with an index two subgroup at the level of signed cosets -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace Line

variable {W : Type} [Group W] (L : Line W) (J : Subgroup W)

def conjugate (b : W) : L.K →* W := (MulAut.conj b).toMonoidHom.comp L.incl

theorem conjugate_apply (b : W) (k : L.K) :
    L.conjugate b k = b * L.incl k * b⁻¹ := rfl

/-- Conjugate the entire inducing subgroup before intersecting with the cut. -/
def atBase (b : W) : Line J where
  K := J.comap (L.conjugate b)
  incl := intoCut J (L.conjugate b)
  inj := by
    intro x y h
    exact Subtype.ext (L.inj ((MulAut.conj b).injective (congrArg Subtype.val h)))
  sign := L.sign.comp (J.comap (L.conjugate b)).subtype

def chart (b : W) : (L.atBase J b).Chart L where
  map := J.subtype
  base := b
  lift k := k.val
  square k := by
    change b * L.incl k.val = L.conjugate b k.val * b
    rw [conjugate_apply,inv_mul_cancel_right]
  full v k h := by
    have he : L.conjugate b k = v.val := by
      rw [conjugate_apply,h,Subgroup.subtype_apply,mul_inv_cancel_right]
    exact ⟨⟨k,show L.conjugate b k ∈ J by rw [he]; exact v.prop⟩,Subtype.ext he⟩
  signs _ := rfl

variable [Finite W]

def row : Row J where
  W := W
  incl := J.subtype
  line := L

def orbit (b : W) : Row J where
  W := J
  incl := MonoidHom.id J
  line := L.atBase J b

variable {J} {χ : W →* ℂ}

/-- If the inducing subgroup crosses the cut there is a single orbit. -/
def oneOrbit (h : Cut J χ) (ho : ∃ k, χ (L.incl k) = -1) :
    DoubleCosets id (fun _ : Unit ↦ L.orbit J 1) (L.row J) where
  chart _ := L.chart J 1
  square _ _ := rfl
  apart _ _ _ _ _ _ := Subsingleton.elim _ _
  cover w := by
    change W at w
    rcases h.dichotomy w with hw|hw
    · refine ⟨(),⟨w,(h.mem w).mpr hw⟩,1,?_⟩
      change w * 1 * L.incl 1 = w
      simp
    · obtain ⟨k,hk⟩ := ho
      have he : w * (L.incl k)⁻¹ ∈ J := by
        rw [h.mem,map_mul,hw]
        have h' := congrArg χ (mul_inv_cancel (L.incl k))
        rwa [map_mul,map_one,hk] at h'
      refine ⟨(),⟨_,he⟩,k,?_⟩
      change w * (L.incl k)⁻¹ * 1 * L.incl k = w
      rw [mul_one,inv_mul_cancel_right]

end Line

end BMSZ.Counting.Cartans
