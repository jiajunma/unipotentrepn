import CombUnipotent.Cartans.RealParameterSpRays

/-! # The infinitesimal condition on lifted Cartan characters -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

def Differential (χ : Torus t k A →* ℂ) (w : Axis t k A → ℤ) : Prop :=
  ∀ v : Lie t k A, HasDerivAt (fun x : ℝ ↦ χ (up (x • v))) (pairing w v) 0

theorem differential_iff (χ : Torus t k A →* ℂ) (w : Axis t k A → ℤ) :
    Differential χ w ↔ ∀ v, χ (up v) = Complex.exp (pairing w v) := by
  constructor
  · intro h v
    have h' := one_parameter (fun x : ℝ ↦ χ (up (x • v))) (pairing w v)
      (fun x y ↦ by rw [add_smul,up_add,map_mul])
      (by rw [zero_smul,up_zero,map_one]) (h v) 1
    simpa using h'
  · intro h v
    simp only [h,pairing_smul]
    simpa using exp_curve (pairing w v) 0

def correction (m : Bool) : Axis t k A → ℤ
  | .inr (.inl _) => m.toNat
  | _ => 0

theorem pairing_correction (m : Bool) (v : Lie t k A) :
    pairing (correction m) v = (m.toNat : ℂ) * ((∑ i, v.val (compactAxis i))/2) := by
  simp [pairing,correction,Lines.Axes,Fintype.sum_sum_type,compactAxis,mul_sum,sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem pairing_normalize (m : Bool) (w : Axis t k A → ℤ) (v : Lie t k A) :
    pairing (w - correction m) v = pairing w v - pairing (correction m) v := by
  simp [pairing,sub_div,sub_mul,sum_sub_distrib]

theorem phase_up (m : Bool) (v : Lie t k A) :
    (phase t k A (up v)) ^ m.toNat = Complex.exp (pairing (correction m) v) := by
  rw [pairing_correction]
  change Complex.exp _ ^ _ = _
  rw [Complex.exp_natCast_mul]

end BMSZ.Counting.CartanSp.Meta
