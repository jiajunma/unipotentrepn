import CombUnipotent.Analysis.OpenCellCompactExtensionContinuous

/-! # A differential algebra of coefficients and its module of scalar sections -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {H R : Type*} {y : R → H} {w : R → ℝ}
  {a : Set (H → ℂ)} {v : Set (H → ℂ)} {f g : H → ℂ}

inductive Poly (a : Set (H → ℂ)) : (H → ℂ) → Prop
  | const (c : ℂ) : Poly a (fun _ ↦ c)
  | generator {f : H → ℂ} : f ∈ a → Poly a f
  | add {f g : H → ℂ} : Poly a f → Poly a g → Poly a (fun x ↦ f x + g x)
  | mul {f g : H → ℂ} : Poly a f → Poly a g → Poly a (fun x ↦ f x * g x)

inductive Jet (a v : Set (H → ℂ)) : (H → ℂ) → Prop
  | zero : Jet a v (fun _ ↦ 0)
  | section' {f : H → ℂ} : f ∈ v → Jet a v f
  | add {f g : H → ℂ} : Jet a v f → Jet a v g → Jet a v (fun x ↦ f x + g x)
  | mul {f g : H → ℂ} : Poly a f → Jet a v g → Jet a v (fun x ↦ f x * g x)

theorem Poly.sum {I : Type*} (s : Finset I) {F : I → H → ℂ} (hf : ∀ i, Poly a (F i)) :
    Poly a (fun x ↦ ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using Poly.const (a := a) 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem Jet.sum {I : Type*} (s : Finset I) {F : I → H → ℂ} (hf : ∀ i, Jet a v (F i)) :
    Jet a v (fun x ↦ ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using Jet.zero (a := a) (v := v)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

variable (h : ∀ z, 1 ≤ w z)
include h

theorem Grows.add (hf : Grows y w f) (hg : Grows y w g) :
    Grows y w (fun x ↦ f x + g x) := by
  obtain ⟨n,C,hC,hf⟩ := hf
  obtain ⟨m,D,hD,hg⟩ := hg
  refine ⟨n+m,C+D,add_nonneg hC hD,fun z ↦ ?_⟩
  rw [add_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add ((hf z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (h z) (Nat.le_add_right _ _)) hC)) ((hg z).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (h z) (Nat.le_add_left _ _)) hD))

omit h in
theorem Grows.mul (hf : Grows y w f) (hg : Grows y w g) :
    Grows y w (fun x ↦ f x * g x) := by
  obtain ⟨n,C,hC,hf⟩ := hf
  obtain ⟨m,D,hD,hg⟩ := hg
  refine ⟨n+m,C*D,mul_nonneg hC hD,fun z ↦ ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hf z) (hg z) (norm_nonneg _) ((norm_nonneg _).trans (hf z))

theorem Fast.add (hf : Fast y w f) (hg : Fast y w g) :
    Fast y w (fun x ↦ f x + g x) := by
  intro n
  obtain ⟨C,hf⟩ := hf n
  obtain ⟨D,hg⟩ := hg n
  refine ⟨C+D,fun z ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (zero_le_one.trans (h _)) _)).trans ?_
  rw [mul_add]
  exact add_le_add (hf z) (hg z)

theorem Fast.mul (hf : Grows y w f) (hg : Fast y w g) :
    Fast y w (fun x ↦ f x * g x) := by
  obtain ⟨n,C,hC,hf⟩ := hf
  intro m
  obtain ⟨D,hg⟩ := hg (n+m)
  refine ⟨C*D,fun z ↦ ?_⟩
  rw [norm_mul]
  calc
    _ ≤ w z ^ m * (C * w z ^ n * ‖g (y z)‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)) (pow_nonneg (zero_le_one.trans (h _)) _)
    _ = C * (w z ^ (n+m) * ‖g (y z)‖) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg _) hC

theorem Poly.grows (ha : ∀ f ∈ a, Grows y w f) (hf : Poly a f) : Grows y w f := by
  induction hf with
  | const c => exact ⟨0,‖c‖,norm_nonneg _,fun z ↦ by simp⟩
  | generator h => exact ha _ h
  | add _ _ ih ih' => exact ih.add h ih'
  | mul _ _ ih ih' => exact ih.mul ih'

theorem Jet.fast (ha : ∀ f ∈ a, Grows y w f) (hv : ∀ f ∈ v, Fast y w f)
    (hf : Jet a v f) : Fast y w f := by
  induction hf with
  | zero => exact fun n ↦ ⟨0,fun z ↦ by simp⟩
  | section' h => exact hv _ h
  | add _ _ ih ih' => exact ih.add h ih'
  | mul hg _ ih => exact ih.mul h (hg.grows h ha)

end Extension
end Compact
end BMSZ.Analysis.OpenCell
