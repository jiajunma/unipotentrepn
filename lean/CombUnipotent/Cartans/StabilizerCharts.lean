import CombUnipotent.Cartans.TwoOrbits

/-! # Transport signed orbits to independent models of the stabilizer -/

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

variable {W K : Type} [Group W] [Group K] [Finite K]
  (L : Line W) (J : Subgroup W) [J.Normal]
  (e : K ≃* J.comap L.incl)

theorem conjugate_mem (b : W) (k : L.K) :
    L.conjugate b k ∈ J ↔ L.incl k ∈ J := by
  rw [conjugate_apply]
  constructor
  · intro hx
    simpa [mul_assoc] using (‹J.Normal›.conj_mem _ hx b⁻¹)
  · exact fun hx ↦ ‹J.Normal›.conj_mem _ hx b

/-- The subgroup is given independently, with an identification of the
stabilizer at the identity. Conjugating changes only its embedding. -/
def oriented (e : K ≃* J.comap L.incl) (b : W) : Line J where
  K := K
  incl := ((L.conjugate b).comp ((J.comap L.incl).subtype.comp e.toMonoidHom)).codRestrict _
    (fun k ↦ (L.conjugate_mem J b _).mpr (e k).prop)
  inj := by
    intro x y h
    exact e.injective (Subtype.ext (L.inj ((MulAut.conj b).injective (congrArg Subtype.val h))))
  sign := (L.sign.comp (J.comap L.incl).subtype).comp e.toMonoidHom

def orientation (b : W) : (L.oriented J e b).Chart L where
  map := J.subtype
  base := b
  lift k := (e k).val
  square k := by
    change b * L.incl (e k).val = L.conjugate b (e k).val * b
    rw [conjugate_apply,inv_mul_cancel_right]
  full v k h := by
    have he : L.conjugate b k = v.val := by
      rw [conjugate_apply,h,Subgroup.subtype_apply,mul_inv_cancel_right]
    have hk : L.incl k ∈ J := (L.conjugate_mem J b k).mp (by rw [he]; exact v.prop)
    obtain ⟨a,ha⟩ := e.surjective ⟨k,hk⟩
    refine ⟨a,Subtype.ext ?_⟩
    change L.conjugate b (e a).val = v.val
    rw [ha]
    exact he
  signs _ := rfl

variable [Finite W]

def inducedOrbit (b : W) : Row J where
  W := J
  incl := MonoidHom.id J
  line := L.oriented J e b

variable {J} {χ : W →* ℂ}

def oneStabilizer (h : Cut J χ) (ho : ∃ k, χ (L.incl k) = -1) :
    DoubleCosets id (fun _ : Unit ↦ L.inducedOrbit J e 1) (L.row J) where
  chart _ := L.orientation J e 1
  square _ _ := rfl
  apart _ _ _ _ _ _ := Subsingleton.elim _ _
  cover w := (L.oneOrbit h ho).cover w

def twoStabilizers (h : Cut J χ) (he : ∀ k, L.incl k ∈ J) (a : W) (ha : χ a = -1) :
    DoubleCosets id (fun z : Bool ↦ L.inducedOrbit J e (axis a z)) (L.row J) where
  chart z := L.orientation J e (axis a z)
  square _ _ := rfl
  apart z t u v k e' := (L.twoOrbits h he a ha).apart z t u v k e'
  cover w := (L.twoOrbits h he a ha).cover w

end Line

end BMSZ.Counting.Cartans
