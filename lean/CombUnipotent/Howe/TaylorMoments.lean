import CombUnipotent.Howe.TaylorMonomial

/-! # Cancellation of every nonconstant term of degree less than the order -/

noncomputable section
namespace BMSZ.Howe.Scale.Taylor
open MeasureTheory
open scoped SchwartzMap

variable {n m : ℕ}

theorem mono_cont (w : List (Fin n)) : Continuous (monomial w) :=
  continuous_list_prod (f := fun (i : Fin n) (x : Box n) ↦ (x i : ℂ)) w
    (fun i _ ↦ Complex.continuous_ofReal.comp (continuous_apply i))

def moment (φ : 𝓢(Box n, ℂ)) (w : List (Fin n)) : ℂ := ∫ x, φ x * monomial w x

/-- The empty list imposes mass one. Every nonempty list of length
less than the order gives the corresponding vanishing moment. -/
def Moments (φ : 𝓢(Box n, ℂ)) (m : ℕ) : Prop :=
  ∀ w : List (Fin n), w.length < m → moment φ w = monomial w 0

variable {φ : 𝓢(Box n, ℂ)}

theorem support_bound {b : ℝ} (hb : ∀ x, φ x ≠ 0 → ‖x‖ ≤ b) : HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Box n) b)
    (fun x hx ↦ by simpa only [Metric.mem_closedBall,dist_zero_right] using hb x hx)

theorem moment_int (hc : HasCompactSupport φ) (w : List (Fin n)) :
    Integrable (fun x ↦ φ x * monomial w x) :=
  (φ.continuous.mul (mono_cont w)).integrable_of_hasCompactSupport hc.mul_right

theorem Deg.integral {f : Box n → ℂ} (hf : Deg m f)
    (hc : HasCompactSupport φ) (hm : Moments φ m) :
    Integrable (fun x ↦ φ x * f x) ∧ (∫ x, φ x * f x) = f 0 := by
  induction hf with
  | zero => simp
  | mono w hw => exact ⟨moment_int hc w,hm w hw⟩
  | @add f g _ _ a b =>
    simp only [mul_add]
    exact ⟨a.1.add b.1,by rw [integral_add a.1 b.1,a.2,b.2]⟩
  | @scale z f _ a =>
    simp only [mul_left_comm (φ _) z]
    exact ⟨a.1.const_mul z,by rw [integral_const_mul,a.2]⟩

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]

theorem cancellation (D : Fin n → E →L[ℂ] E) (v : E) (L : E →L[ℂ] ℂ) (h : ℝ)
    (hc : HasCompactSupport φ) (hm : Moments φ (m+1)) :
    Integrable (fun x ↦ φ x * L (polynomial D (m+1) (h • x) v)) ∧
    (∫ x, φ x * L (polynomial D (m+1) (h • x) v)) = L v := by
  have e := (evaluation D (m+1) h id L v).integral hc hm
  refine ⟨e.1,e.2.trans ?_⟩
  change L (polynomial D (m+1) (h • (0:Box n)) v) = _
  rw [smul_zero,at_origin]

end BMSZ.Howe.Scale.Taylor
