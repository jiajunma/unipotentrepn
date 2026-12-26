import CombUnipotent.CountingProof.CartanTransport

/-! # From the parity of a Cartan weight to the split multiplicity in (8.16) -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm
open scoped Classical
variable {I : Type}

open Orbit DualPart
variable [Fintype I]

namespace Metric

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Perm I) V} [ρ.IsIrreducible] (M : Metric ρ)

/-- The eta multiplicity computed in the coordinates of the real
quaternionic inducing flag. The argument is the unshifted eigenvalue. -/
def orientedMultiplicity (a : ℂ) : ℕ :=
  inducedMultiplicity (V := M.part a) (intoStar I) eta (M.summand a)

theorem oriented_branch (i : Branch) :
    M.orientedMultiplicity (shifted I i.eigen) = if i = .I then 1 else 0 := by
  rw [orientedMultiplicity,shifted_multiplicity]
  cases i
  · exact M.eq_8_16.1
  · exact M.eq_8_16.2

theorem weight_multiplicity (x : Doubled I → ℤ) :
    M.orientedMultiplicity (parity (signOf x)) =
      if branch (2 * Fintype.card I) (negatives x) = .I then 1 else 0 := by
  have h := M.oriented_branch (branch (2 * Fintype.card I) (negatives x))
  rw [orientation_factor] at h
  exact (congrArg M.orientedMultiplicity (shifted_twice I (parity (signOf x)))).symm.trans h

theorem all_positive {x : Doubled I → ℤ} (hx : ∀ i, 0 < x i) :
    M.orientedMultiplicity (parity (signOf x)) =
      if Fintype.card I % 2 = 0 then 1 else 0 := by
  rw [weight_multiplicity]
  have h : negatives x = 0 := by
    simp [negatives,fun i ↦ (hx i).not_gt]
  rw [h,branch,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  split_ifs <;> first | rfl | omega | contradiction

/-- The two summands have different labels in standard and quaternionic
coordinates precisely in odd half rank. -/
theorem shift_iff : shifted I 1 = 1 ↔ Fintype.card I % 2 = 0 := by
  rw [shifted,mul_one,alternate_parity,neg_one_pow_eq_ite]
  split <;> norm_num [Nat.even_iff] at * <;> omega

variable {xs : DualPart} {z : Signs}

theorem exceptional_weight (h : DualOrbit xs (root .Dstar)) (hz : Form xs .Dstar z)
    (he : Exceptional xs .Dstar) (hn : nb xs .Dstar = 2 * Fintype.card I)
    (x : Doubled I → ℤ) :
    M.orientedMultiplicity (parity (signOf x)) =
      count xs .Dstar z (branch (nb xs .Dstar) (negatives x)) := by
  rw [exceptional_count h hz he,hn,weight_multiplicity]

end Metric

end BMSZ.Counting.Paired
