import CombUnipotent.Howe.TaylorDilation
import CombUnipotent.Howe.SmallProfile

/-! # Compact test kernels of any finite order on each real chart -/

noncomputable section
namespace BMSZ.Howe.Scale.Taylor
open MeasureTheory
open scoped SchwartzMap

variable {n k : ℕ} {b : ℝ} {φ : 𝓢(Box n, ℂ)}

theorem raise_order (hk : 0 < k) (hφ : ∀ x, φ x ≠ 0 → ‖x‖ ≤ b) (hm : Moments φ k) :
    ∃ ψ : 𝓢(Box n, ℂ), (∀ x, ψ x ≠ 0 → ‖x‖ ≤ b) ∧ Moments ψ (k+1) := by
  obtain ⟨ψ,hψ,hs⟩ := halved hφ
  let a := (2:ℂ)^k
  have ha : a ≠ 1 := by
    have h : (2:ℝ)^k ≠ 1 := ne_of_gt (one_lt_pow₀ (by norm_num) hk.ne')
    unfold a
    exact_mod_cast h
  refine ⟨(a-1)⁻¹ • (a • ψ - φ),?_,fun w hw ↦ ?_⟩
  · intro x hx
    by_contra h
    have e := not_ne_iff.mp (mt (hφ x) h)
    have f := not_ne_iff.mp (mt (hψ x) h)
    exact hx (by simp [e,f])
  rw [moment_sub a (support_bound hφ) (support_bound hψ)]
  have eq := hs w
  by_cases e : w = []
  · subst w
    simp only [List.length_nil,pow_zero,one_mul] at eq
    simp only [eq,hm [] hk,mono_zero,↓reduceIte,mul_one,inv_mul_cancel₀ (sub_ne_zero.mpr ha)]
  rw [mono_zero,ite_eq_right e]
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hw) with lt | rfl
  · have z := hm w lt
    rw [mono_zero,ite_eq_right e] at z
    rw [z] at eq
    have z' := (mul_eq_zero.mp eq).resolve_left (by positivity)
    rw [z,z',mul_zero,sub_zero,mul_zero]
  · rw [show a * moment ψ w = moment φ w from eq,sub_self,mul_zero]

/-- There is no lower bound on the radius and no restriction on the
dimension or on the number of moments to cancel. -/
theorem kernel_exists (n : ℕ) {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∃ φ : 𝓢(Box n, ℂ), (∀ x, φ x ≠ 0 → ‖x‖ ≤ b) ∧ Moments φ (m+1) := by
  induction m with
  | zero =>
    let p := profile n b hb
    refine ⟨p.f,p.bound,fun w hw ↦ ?_⟩
    have h : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    simpa [h,moment,monomial] using p.mass
  | succ m ih =>
    obtain ⟨φ,hφ,hm⟩ := ih
    exact raise_order (Nat.succ_pos _) hφ hm

end BMSZ.Howe.Scale.Taylor
