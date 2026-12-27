import CombUnipotent.Analysis.SharpVacuum

/-! # Factoring the compact phases out of the vacuum coefficient -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open Heisenberg
open scoped InnerProductSpace ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] {l : ℕ} (B : Oscillator G l)

def Rotates (k : G) : Prop :=
  (B.atPoint k).op (Vacuum.vector l) = B.vacuum k • Vacuum.vector l

theorem vacuum_one : B.vacuum 1 = 1 := by
  rw [Oscillator.vacuum_eq,B.one,Heisenberg.unit]

theorem vacuum_inverse (x : G) : star (B.vacuum x) = B.vacuum x⁻¹ := by
  rw [Oscillator.vacuum_eq,Oscillator.vacuum_eq,
    ← (B.atPoint x).iso ((B.atPoint x⁻¹).op _),← B.mul,mul_inv_cancel,B.one,pairing_wave,
    pairing_wave,← starRingEnd_apply,inner_conj_symm]

variable {B} {k : G}

theorem Rotates.right (h : Rotates B k) (x : G) :
    B.vacuum (x*k) = B.vacuum k * B.vacuum x := by
  unfold Rotates at h
  rw [Oscillator.vacuum_eq,B.mul,h,map_smul,pairing_wave,map_smul,inner_smul_right,← pairing_wave,
    ← Oscillator.vacuum_eq]

theorem Rotates.norm (h : Rotates B k) : ‖B.vacuum k‖ = 1 := by
  have he := h.right k⁻¹
  rw [inv_mul_cancel,vacuum_one,← vacuum_inverse] at he
  have h₁ := congrArg (fun z : ℂ ↦ ‖z‖) he
  rw [norm_one,norm_mul,norm_star] at h₁
  nlinarith [norm_nonneg (B.vacuum k)]

theorem Rotates.left (h : Rotates B k⁻¹) (x : G) :
    B.vacuum (k*x) = B.vacuum k * B.vacuum x := by
  apply star_injective
  rw [vacuum_inverse,mul_inv_rev,h.right,star_mul,vacuum_inverse,vacuum_inverse,mul_comm]

theorem Rotates.conjugate (h : Rotates B k⁻¹) (x : G) :
    B.vacuum (k*x*k⁻¹) = B.vacuum x := by
  have he := h.right k
  rw [mul_inv_cancel,vacuum_one] at he
  rw [h.right,h.left,← mul_assoc,← he,one_mul]

end BMSZ.Analysis.Sharp
