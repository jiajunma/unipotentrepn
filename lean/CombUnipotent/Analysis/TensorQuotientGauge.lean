import CombUnipotent.Analysis.TensorQuotientSeminorm

/-!
# Projective seminorms and quotient seminorms commute

The identity also holds for zero seminorms and nonclosed kernels.
-/

noncomputable section
namespace BMSZ.Analysis
open TensorQuotient

variable {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
  (A : E →L[ℂ] U) (B : F →L[ℂ] V) (hA : Function.Surjective A) (hB : Function.Surjective B)

namespace Projective

@[simp] theorem op_elementary (x : E) (y : F) :
    op A B (elementary x y) = elementary (A x) (B y) := rfl

include hA hB in
theorem op_surjective : Function.Surjective (op A B) := by
  intro z
  induction z using induct with
  | h x y =>
    obtain ⟨a,rfl⟩ := hA x
    obtain ⟨b,rfl⟩ := hB y
    exact ⟨elementary a b,rfl⟩
  | ha _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨x+y,map_add _ _ _⟩

omit [TopologicalSpace E] [TopologicalSpace F] in
theorem le_gauge {p : Seminorm ℂ E} {q : Seminorm ℂ F} {s : Seminorm ℂ (Projective E F)}
    (h : ∀ x y, s (elementary x y) ≤ p x * q y) : s ≤ gauge p q :=
  (tensorGenerators p q).le_gauge s (fun z ↦ h z.1 z.2)

omit [TopologicalSpace F] [TopologicalSpace V] in
/-- Descend a bound involving one arbitrary nonnegative factor, including zero. -/
theorem le_mul_push (p : Seminorm ℂ E) {x : U} {b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, A a = x → b ≤ p a * c) : b ≤ push A.toLinearMap hA p x * c := by
  rcases hc.eq_or_lt with h0 | hpos
  · subst c
    obtain ⟨a,rfl⟩ := hA x
    simpa using h a rfl
  rw [← div_le_iff₀ hpos]
  exact push_le _ _ _ fun a ha ↦ (div_le_iff₀ hpos).mpr (h a ha)

theorem push_gauge (p : Seminorm ℂ E) (q : Seminorm ℂ F) :
    push (op A B).toLinearMap (op_surjective A B hA hB) (gauge p q) =
      gauge (push A.toLinearMap hA p) (push B.toLinearMap hB q) := by
  let R := push (op A B).toLinearMap (op_surjective A B hA hB) (gauge p q)
  let S := gauge (push A.toLinearMap hA p) (push B.toLinearMap hB q)
  have h (x : E) (y : F) : R (elementary (A x) (B y)) ≤ p x * q y :=
    (push_apply _ _ (gauge p q) (elementary x y)).trans (projective_tmul p q x y)
  apply le_antisymm
  · apply le_gauge
    intro u v
    apply le_mul_push A hA p (apply_nonneg _ _)
    rintro x rfl
    rw [mul_comm]
    apply le_mul_push B hB q (apply_nonneg _ _)
    rintro y rfl
    exact (h x y).trans_eq (mul_comm _ _)
  · have hs : S.comp (op A B).toLinearMap ≤ gauge p q := by
      apply le_gauge
      intro x y
      exact (projective_tmul _ _ (A x) (B y)).trans
        (mul_le_mul (push_apply A.toLinearMap hA p x) (push_apply B.toLinearMap hB q y)
          (apply_nonneg _ _) (apply_nonneg _ _))
    intro z
    apply push_le
    rintro x rfl
    exact hs x

end Projective

theorem CompletedTensor.map_denseRange (hA : Function.Surjective A) (hB : Function.Surjective B) :
    DenseRange (CompletedTensor.map A B) :=
  dense_completion _ (Projective.op_surjective A B hA hB)

end BMSZ.Analysis
