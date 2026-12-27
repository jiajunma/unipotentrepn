import CombUnipotent.MYD.IntegralBranches
import CombUnipotent.MYD.TruncationDescent

/-!
# Section 11 as identities of integral operators

The inner cycle may be presented by any list with the prescribed realization.
In particular zero coefficients, duplicate rows and final zero pairs do not
change any of the branches of (11.11)–(11.14).
-/

noncomputable section
namespace ACResult
open ILS

/-- The determinant bit in (11.11). -/
def linearPre (w : Fin 2) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  if w = 1 then linearTwist (-1) (-1) else LinearMap.id

/-- The inner augmentation, followed by the power of T in (11.10). -/
def linearMiddle (τ : PBP) (k : ℤ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  (linearT τ.paperGammaTau).comp (linearAugment (k,k))

/-- The last augmentation and the sign bit of the tail.
A negative coordinate gives the zero operator. -/
def linearFamily (a b : ℤ) (e : Fin 2) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  if 0 ≤ a ∧ 0 ≤ b then
    (if e = 1 then linearTwist 1 (-1) else LinearMap.id).comp (linearAugment (a,b))
  else 0

theorem realize_pre (L : ACResult) (w : Fin 2) :
    realize (L.pre w) = linearPre w L.realize := by
  rw [linearPre]
  split <;> rename_i hw
  · rw [← realize_twist]
    simp [pre, ILS.innerPreTwist, hw, twistBD]
  · simp [pre, ILS.innerPreTwist, hw]

theorem realize_middle (L : ACResult) (τ : PBP) (k : ℤ) :
    (L.intermediate τ k).realize = linearMiddle τ k L.realize := by
  rw [linearMiddle, LinearMap.comp_apply, ← realize_augment, ← realize_T]
  simp only [intermediate, augment, charTwistCM, List.map_map, Function.comp_def]

theorem realize_family (L : ACResult) (a b : ℤ) (e : Fin 2) :
    (L.family a b e).realize = linearFamily a b e L.realize := by
  simp only [family, linearFamily]
  split_ifs <;> simp only [LinearMap.comp_apply, realize_twist, realize_augment,
    LinearMap.id_apply, LinearMap.zero_apply, realize_nil]

end ACResult

namespace PBP
open ACResult ILS
variable {τ υ : PBP}

/-- The commutative diagram of an actual descent, (11.2). -/
theorem IsDescent.linear_cycle_step (hd : τ.IsDescent υ) (hn : τ.depth ≠ 0) (wp : PPSet) :
    (τ.cycle wp).realize =
      AC.linearStep τ.γ τ.signature.1 τ.signature.2 τ.epsilon
        (if τ.γ = .C ∨ τ.γ = .M then wp.epsilon else 0)
        (υ.cycle (wp.descend τ.γ)).realize := by
  rw [hd.cycle_step hn, AC.realize_step]

/-- The standard branch (11.11). -/
def linearStandard (τ : PBP) (w : Fin 2) (n : ℕ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  (linearFamily τ.paperTailSignature.1 τ.paperTailSignature.2 τ.epsilon).comp
    ((linearMiddle τ n).comp (linearPre w))

/-- The two terms (11.13) and (11.14) indexed by the sign of the cut.
The subtraction in the outer augmentation is in the opposite coordinate. -/
def linearBranch (τ : PBP) (p : Bool) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  let a := τ.paperTailSignature.1 - if p then 0 else 1
  let b := τ.paperTailSignature.2 - if p then 1 else 0
  (linearFamily a b τ.epsilon).comp
    ((linearMiddle τ 0).comp (linearTruncate (if p then (1,0) else (0,1))))

theorem realize_standard (τ : PBP) (L : ACResult) (w : Fin 2) (n : ℕ) :
    (τ.standardCycle L w n).realize = τ.linearStandard w n L.realize := by
  rw [standardCycle, realize_family, realize_middle, realize_pre]
  rfl

theorem realize_plus (τ : PBP) (L : ACResult) :
    (τ.plusCycle L).realize = τ.linearBranch true L.realize := by
  have h : L.truncPlus.realize = linearTruncate (1,0) L.realize := realize_cut L true
  rw [plusCycle, realize_family, realize_middle, h]
  simp only [linearBranch, ↓reduceIte, sub_zero, LinearMap.comp_apply]

theorem realize_minus (τ : PBP) (L : ACResult) :
    (τ.minusCycle L).realize = τ.linearBranch false L.realize := by
  have h : L.truncMinus.realize = linearTruncate (0,1) L.realize := realize_cut L false
  rw [minusCycle, realize_family, realize_middle, h]
  simp only [linearBranch, Bool.false_eq_true, ↓reduceIte, sub_zero, LinearMap.comp_apply]

end PBP

namespace DualPart
open BMSZ.Orbit SignatureCounts ACResult
variable {dp : DualPart} {b : Bool} {τ : PBP} {w : PPSet}

/-- Formula (11.11) as a composite, for any representative of the input cycle. -/
theorem linear_11_5_a (h : OrbitInput dp (bdLabel b)) (t : BDParam dp b τ w)
    (hlt : row dp 3 < row dp 2) :
    (τ.cycle w).realize = τ.linearStandard w.epsilon
      (standardParameter dp.tail (bdLabel b).dualDescent) (τ.twiceCycle w).realize := by
  rw [lemma_11_5_a_integral h t hlt, PBP.realize_standard]

/-- Formula (11.12) as the sum of two homomorphisms on the inner cycle. -/
theorem linear_11_5_b (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ [])
    (t : BDParam dp b τ w) (he : row dp 2 = row dp 3) :
    (τ.cycle w).realize =
      (τ.linearBranch true + τ.linearBranch false) (τ.twiceCycle w).realize := by
  rw [lemma_11_5_b_integral h hn t he, PBP.realize_plus, PBP.realize_minus, LinearMap.add_apply]

end DualPart
