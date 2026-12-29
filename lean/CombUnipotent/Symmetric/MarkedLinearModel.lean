import CombUnipotent.Symmetric.MarkedLinearFrame

/-! # Real and quaternionic structures with a prescribed action on the coordinate lines -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Orbit
open scoped ComplexConjugate

variable {n : ℕ} (x : Marked n) (q : Bool)

/-- Put the factor in the signed square on the earlier endpoint of each pair. -/
def jfactor (i : Fin n) : ℂ := if i < x.partner i then jsign q else 1

theorem jfactor_ne (i : Fin n) : x.jfactor q i ≠ 0 := by
  unfold jfactor
  split
  · exact left_ne_zero_of_mul_eq_one (jsign_sq q)
  · exact one_ne_zero

theorem jfactor_square (h : q = true → x.perfect) (i : Fin n) :
    x.jfactor q (x.partner i) * conj (x.jfactor q i) = jsign q := by
  rcases lt_trichotomy i (x.partner i) with hi | hi | hi
  · simp [jfactor, x.twice i, hi, hi.not_gt]
  · have hq : q = false := Bool.eq_false_iff.mpr (fun hq ↦ h hq i hi.symm)
    simp [jfactor, hq, jsign]
  · simp [jfactor, x.twice i, hi, hi.not_gt]

def partnerJ : (Fin n → ℂ) →ₗ⋆[ℂ] (Fin n → ℂ) where
  toFun v i := x.jfactor q (x.partner i) * conj (v (x.partner i))
  map_add' v w := by funext i; simp [mul_add]
  map_smul' c v := by funext i; simp [mul_left_comm]

theorem partnerJ_square (h : q = true → x.perfect) : JSquare q (x.partnerJ q) := by
  intro v
  funext i
  change x.jfactor q (x.partner i) * conj (x.jfactor q (x.partner (x.partner i)) *
    conj (v (x.partner (x.partner i)))) = jsign q * v i
  rw [x.twice i, map_mul, starRingEnd_self_apply, ← mul_assoc, x.jfactor_square q h]

theorem partnerJ_basis (i : Fin n) :
    x.partnerJ q (Pi.basisFun ℂ (Fin n) i) =
      x.jfactor q i • Pi.basisFun ℂ (Fin n) (x.partner i) := by
  funext j
  by_cases he : j = x.partner i
  · subst j
    simp [partnerJ, x.twice i, Pi.basisFun_apply]
  · have hn : x.partner j ≠ i :=
      fun e ↦ he ((x.twice j).symm.trans (congrArg x.partner e))
    simp [partnerJ, Pi.basisFun_apply, Pi.single_apply, he, hn]

def linearModel (h : q = true → x.perfect) : LinearData q (Fin n → ℂ) where
  J := x.partnerJ q
  square := x.partnerJ_square q h

theorem model_frame (h : q = true → x.perfect) :
    x.LinearFrame (x.linearModel q h) (Pi.basisFun ℂ (Fin n)) :=
  fun i ↦ ⟨Units.mk0 _ (x.jfactor_ne q i), x.partnerJ_basis q i⟩

end BMSZ.Counting.Symmetric.Marked
