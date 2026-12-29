import CombUnipotent.Howe.JointChanges

/-!
# The three triangular operator calculations

An upper direction has no creation block. On the selected
rectangle its linear block is strictly triangular and its contraction
block vanishes. Opposite directions are checked by transposition
against the same polynomial.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open Analysis.SectionTen.Moment Fock
open Complex (I)
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]
  {H : ClassicalSpace E}
variable (b : Darboux H ι)
variable {l : ℕ} (z : Fin l → Fin l → ι)

def PositiveBlock (Y : Module.End ℂ E) : Prop :=
  raisePart b Y = 0 ∧ diagonalSum (linearPart b Y) = 0 ∧
  Strict z (linearPart b Y) ∧ ∀ i j a c, lowerPart b Y (z i j) (z a c) = 0

def NegativeBlock (Y : Module.End ℂ E) : Prop :=
  lowerPart b Y = 0 ∧ diagonalSum (linearPart b Y) = 0 ∧
  Strict z (opposite (linearPart b Y)) ∧ ∀ i j a c, raisePart b Y (z i j) (z a c) = 0

def DiagonalBlock (Y : Module.End ℂ E) (a c : Fin l → ℂ) : Prop :=
  lowerPart b Y = 0 ∧ raisePart b Y = 0 ∧ Scales z (linearPart b Y) a c

theorem create_zero (p : Poly ι) : create 0 p = 0 := by simp [create]
theorem contract_zero (p : Poly ι) : contract 0 p = 0 := by simp [contract]

variable [FiniteDimensional ℂ E] {Y : Module.End ℂ E} {u : Fin l → ℕ}
  (hy : Y ∈ H.g) (hu : Antitone u)
include hy hu

theorem positive_flag (h : PositiveBlock b z Y) :
    Quantization.quantize H (letters b) Y (flag z u) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  rw [normal_order b hy,h₃.kill hu,h₂,h₁,create_zero,contract_flag _ _ _ h₄]
  simp

theorem negative_flag (h : NegativeBlock b z Y) (p : Poly ι) :
    pairing (Quantization.quantize H (letters b) Y p) (flag z u) = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  rw [normal_order b hy,h₁,contract_zero,h₂,zero_smul,add_zero,zero_sub,
    ← neg_one_smul ℂ (create _ _),add_left,field_transpose,h₃.kill hu,
    zero_right,smul_left,smul_left,create_transpose,
    contract_flag _ _ _ (fun i j a c ↦ by rw [h₄,map_zero]),zero_right]
  ring

theorem diagonal_flag {a c : Fin l → ℂ} (h : DiagonalBlock b z Y a c) :
    Quantization.quantize H (letters b) Y (flag z u) =
      ((∑ i, (u i : ℂ) * (a i + c i)) + diagonalSum (linearPart b Y) / 2) • flag z u := by
  rw [normal_order b hy,h.1,h.2.1,contract_zero,create_zero,sub_zero,zero_add,
    h.2.2.weight hu,smul_smul,← add_smul,div_eq_mul_inv,mul_comm _ (2:ℂ)⁻¹]

end BMSZ.Howe.JointTest
