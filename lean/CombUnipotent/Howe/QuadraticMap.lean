import CombUnipotent.Howe.Rectangular

/-!
# From invariant scalar quadratics to the linear centralizer

Use the nondegenerate complex bilinear form on the classical space
to identify the second argument of a polarized quadratic with an
endomorphism. This avoids choosing bases and applies to the entire
symplectic space before either eigenphase is selected.
-/

noncomputable section
namespace BMSZ.Howe
open Module
open LinearMap.BilinForm

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem polarize_two {q : E → ℂ} (hq : q ∈ homogeneous E 2) :
    ∃ b : LinearMap.BilinForm ℂ E, (∀ x y, b x y = b y x) ∧ ∀ x, q x = b x x := by
  induction hq using Submodule.span_induction with
  | mem q h =>
    obtain ⟨L, rfl⟩ := h
    exact ⟨L.smulRight L, fun x y ↦ mul_comm (L x) (L y), fun x ↦ pow_two (L x)⟩
  | zero => exact ⟨0, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨a, ha, ea⟩ := hf
    obtain ⟨b, hb, eb⟩ := hg
    exact ⟨a + b, fun x y ↦ congrArg₂ (· + ·) (ha x y) (hb x y),
      fun x ↦ congrArg₂ (· + ·) (ea x) (eb x)⟩
  | smul c f _ hf =>
    obtain ⟨a, ha, ea⟩ := hf
    exact ⟨c • a, fun x y ↦ congrArg (c • ·) (ha x y), fun x ↦ congrArg (c • ·) (ea x)⟩

theorem polarization_invariant {q : E → ℂ} {b : LinearMap.BilinForm ℂ E}
    (hs : ∀ x y, b x y = b y x) (hd : ∀ x, q x = b x x)
    (g : End ℂ E) (h : ∀ x, q (g x) = q x) (x y : E) : b (g x) (g y) = b x y := by
  have h₁ := h (x + y)
  simp_rw [hd] at h h₁
  rw [map_add g, add_left, add_right, add_right, h, h, hs (g y), add_left, add_right,
    add_right, hs y x] at h₁
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  linear_combination h₁

variable [FiniteDimensional ℂ E] (H : ClassicalSpace E)

theorem classical_represent (b : LinearMap.BilinForm ℂ E) :
    ∃ T : End ℂ E, ∀ x y, b x y = H.B x (T y) := by
  refine ⟨(H.B.flip.toDual H.nondegenerate.flip).symm.toLinearMap.comp b.flip,
    fun x y ↦ ?_⟩
  exact (apply_toDual_symm_apply (B := H.B.flip) (hB := H.nondegenerate.flip)
    (b.flip y) x).symm

theorem quadratic_map {G : Set (End ℂ E)}
    (hG : ∀ g ∈ G, Function.Surjective g ∧ ∀ x y, H.B (g x) (g y) = H.B x y)
    {q : E → ℂ} (hq : q ∈ invariant G 2) :
    ∃ T : End ℂ E, Centralizes G T ∧ (∀ x, q x = H.B x (T x)) ∧
      ∀ x y, H.B x (T y) = H.B y (T x) := by
  obtain ⟨b, hs, hd⟩ := polarize_two hq.1
  obtain ⟨T, he⟩ := classical_represent H b
  refine ⟨T, ?_, fun x ↦ (hd x).trans (he x x), fun x y ↦ by rw [← he, ← he, hs]⟩
  intro g hg y
  apply H.form_ext_right
  intro x
  obtain ⟨x, rfl⟩ := (hG g hg).1 x
  rw [← he, (hG g hg).2, ← he, polarization_invariant hs hd g (hq.2 g hg)]

end BMSZ.Howe
