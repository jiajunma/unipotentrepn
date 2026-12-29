import CombUnipotent.Analysis.NativeRallisPaper

/-! # Left translation on the smooth compact model -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup ClassicalGroup.Family Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

variable {R : ClassicalGroup}

namespace Move
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

def shift (k : K) : C(K,ℂ) →L[ℂ] C(K,ℂ) :=
  ContinuousMap.compCLM ℂ ℂ ⟨fun x ↦ k*x,continuous_const.mul continuous_id⟩

theorem shift_apply (k : K) (f : C(K,ℂ)) (x : K) : shift k f x = f (k*x) := rfl

theorem undo (k : K) (f : C(K,ℂ)) : shift k⁻¹ (shift k f) = f := by
  ext x
  rw [shift_apply,shift_apply,mul_inv_cancel_left]

theorem shift_injective (k : K) : Function.Injective (shift k) :=
  Function.LeftInverse.injective (undo k)

theorem shift_order (k : K) {Z : Set (ℝ → K)} {n : ℕ} {f : K → ℂ}
    (h : Extension.order Z f n) : Extension.order Z (fun x ↦ f (k*x)) n := by
  induction n generalizing f with
  | zero =>
    rw [Extension.order] at h ⊢
    exact h.comp (continuous_const.mul continuous_id)
  | succ n ih =>
    rw [Extension.order] at h ⊢
    refine ⟨h.1.comp (continuous_const.mul continuous_id),fun d hd ↦ ?_⟩
    obtain ⟨g,hg,he⟩ := h.2 d hd
    exact ⟨_,ih hg,fun x ↦ by simpa only [mul_assoc] using he (k*x)⟩

theorem shift_smooth (k : K) {Z : Set (ℝ → K)} {f : C(K,ℂ)}
    (h : f ∈ Extension.smooth Z) : shift k f ∈ Extension.smooth Z :=
  fun n ↦ shift_order k (h n)

end Move

end BMSZ.Theory.SiegelSeed
