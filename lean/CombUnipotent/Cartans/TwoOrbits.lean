import CombUnipotent.Cartans.Intersection

/-! # The two orientations as disjoint sets of Cartan parameters -/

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

variable {W : Type} [Group W] [Finite W] (L : Line W) {J : Subgroup W} {χ : W →* ℂ}

def axis (a : W) (z : Bool) : W := if z then a else 1

/-- If the inducing subgroup is even, the two choices of orientation
give disjoint orbits and exhaust the full parameter set. -/
def twoOrbits (h : Cut J χ) (he : ∀ k, L.incl k ∈ J) (a : W) (ha : χ a = -1) :
    DoubleCosets id (fun z : Bool ↦ L.orbit J (axis a z)) (L.row J) where
  chart z := L.chart J (axis a z)
  square _ _ := rfl
  apart z t u v k e := by
    change J at u v
    change L.K at k
    change u.val * axis a z * L.incl k = v.val * axis a t at e
    have eq := congrArg χ e
    rw [map_mul,map_mul,map_mul,(h.mem _).mp u.prop,(h.mem _).mp v.prop,
      (h.mem _).mp (he k),one_mul,mul_one,one_mul] at eq
    cases z <;> cases t <;> first | rfl | norm_num [axis,ha] at eq
  cover w := by
    change W at w
    rcases h.dichotomy w with hw|hw
    · refine ⟨false,⟨w,(h.mem w).mpr hw⟩,1,?_⟩
      change w * 1 * L.incl 1 = w
      simp
    · have he' : w * a⁻¹ ∈ J := by
        rw [h.mem,map_mul,hw]
        have h' := congrArg χ (mul_inv_cancel a)
        rwa [map_mul,map_one,ha] at h'
      refine ⟨true,⟨_,he'⟩,1,?_⟩
      change w * a⁻¹ * a * L.incl 1 = w
      simp

theorem trace_one (h : Cut J χ) (ho : ∃ k, χ (L.incl k) = -1) (g : J) :
    (L.row J).trace g = (L.orbit J 1).trace g := by
  simpa using ((L.oneOrbit h ho).character g).symm

theorem trace_two (h : Cut J χ) (he : ∀ k, L.incl k ∈ J) (a : W) (ha : χ a = -1) (g : J) :
    (L.row J).trace g = (L.orbit J 1).trace g + (L.orbit J a).trace g := by
  simpa [Fintype.sum_bool,axis,add_comm] using ((L.twoOrbits h he a ha).character g).symm

end Line

end BMSZ.Counting.Cartans
