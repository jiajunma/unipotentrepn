import CombUnipotent.Analysis.SharpSphericalQuotient
import CombUnipotent.Analysis.SharpInduced

/-! # An interval of orders at the split quaternionic wall -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical


open SectionTen.InductionStep Symplectic ActualMargins

def parameter (A : ClassicalGroup) (κ : ℕ) (τ : ℝ) :=
  1 - (κ+τ) / A.sig.kind.nu A.sig.dim

variable {S A U : ClassicalGroup} {κ : ℕ} {τ : ℝ}

theorem parameter_bounds (hν : 0 < A.sig.kind.nu A.sig.dim)
    (h₀ : 0 ≤ (κ:ℝ)+τ) (h₁ : (κ:ℝ)+τ ≤ A.sig.kind.nu A.sig.dim) :
    0 ≤ parameter A κ τ ∧ parameter A κ τ ≤ 1 ∧
      order A (parameter A κ τ) = -(κ:ℝ)-τ := by
  unfold parameter order
  refine ⟨sub_nonneg.mpr ((div_le_one hν).mpr h₁),sub_le_self _ (div_nonneg h₀ hν.le),?_⟩
  rw [sub_right_comm,sub_self,zero_sub,neg_mul,div_mul_cancel₀ _ hν.ne']
  ring

variable (e : Split S.sig A.sig U.sig κ) (k : S.sig.kind = .Cstar)

include e k

theorem split_exponents (τ : ℝ) :
    first S.sig A.sig (-(κ:ℝ)-τ) = 3-τ ∧ second S.sig A.sig U.sig = 2 ∧
    S.sig.kind.delta = 4 ∧ S.sig.kind.extra = 1 ∧ A.sig.kind.extra = 1 := by
  rw [e.first_gap,e.ambient_gap,k,e.src,k]
  norm_num [Kind.delta,Kind.mult,Kind.extra,Kind.dual]
  ring

theorem split_order (hτ : -1 ≤ τ) :
    corrected S.sig A.sig (-(κ:ℝ)-τ) =
      S.sig.kind.nu S.sig.dim + 1 - τ - U.sig.dim := by
  obtain ⟨hd,he,hδ,_⟩ := split_exponents e k τ
  rw [corrected,loss,hd,hδ,max_eq_left (by linarith)]
  unfold second at he
  linarith

theorem split_range (hτ : 0 ≤ τ) (ht : τ < 3) :
    0 < first S.sig A.sig (-(κ:ℝ)-τ) ∧
    (S.sig.kind.delta < first S.sig A.sig (-(κ:ℝ)-τ) + second S.sig A.sig U.sig ↔ τ < 1) ∧
    ¬ S.sig.kind.nu S.sig.dim + S.sig.kind.extra - U.sig.dim <
      corrected S.sig A.sig (-(κ:ℝ)-τ) ∧
    corrected S.sig A.sig (-(κ:ℝ)-τ) < (A.sig.dim:ℝ) - S.sig.kind.nu S.sig.dim := by
  obtain ⟨hd,he,hδ,h₁,_⟩ := split_exponents e k τ
  rw [hd,hδ,h₁,split_order e k (by linarith : -1 ≤ τ)]
  unfold second at he ⊢
  refine ⟨by linarith,⟨fun _ ↦ by linarith,fun _ ↦ by linarith⟩,by linarith,by linarith⟩

end BMSZ.Analysis.Sharp
