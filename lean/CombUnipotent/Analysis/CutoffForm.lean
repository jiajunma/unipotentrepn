import CombUnipotent.Analysis.CutoffExtension
import CombUnipotent.Analysis.FormIntegral

/-!
# The bilinear form (7.14) on compact sections

Use any two linear parametrizations of the sections by topological
vector spaces. This lets the actual section topology enter through
the two seminorms controlling evaluation uniformly on the compact base.
-/

noncomputable section
namespace BMSZ.Analysis.Cutoff

open MeasureTheory Filter Function

variable {G K E F A B : Type*} [MeasurableSpace K] [MeasurableSpace G]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  {dg : Measure G} {dk : Measure K} (C : CompactModel dk G E F)
  (i : A →ₗ[ℂ] (K → E)) (j : B →ₗ[ℂ] (K → F))

def CompactModel.pointwise (g : G) (k : K) : Pairing A B :=
  LinearMap.mk₂ ℂ (fun x y ↦ C.kernel (i x) (j y) g k)
    (by intro; intros; simp [kernel, mul_add])
    (by intro; intros; simp [kernel]; ring)
    (by intro; intros; simp [kernel, mul_add])
    (by intro; intros; simp [kernel]; ring)

variable {C} [TopologicalSpace K] {Ω : Set K} {u : Exhaustion Ω}
  {X X₀ : Submodule ℂ (K → E)} {Y Y₀ : Submodule ℂ (K → F)}
  {n m : ℕ} {s : Kind} {N M χ μ : ℝ}
  [CompactSpace K] [SFinite dk]
  (D : Radial dg dk s N M χ μ n m C.U C.ρ) (hμ : 2*|χ| - M/2 - s.mult < μ)
  (R : Realized C u X X₀ Y Y₀)
  [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]
  {p : Seminorm ℂ A} {q : Seminorm ℂ B}

include D hμ R in
theorem Realized.continuous_pair (hi : ∀ x, i x ∈ X) (hj : ∀ y, j y ∈ Y)
    (hp : Continuous p) (hq : Continuous q)
    (hu : ∀ x k, C.p (i x k) ≤ p x) (hv : ∀ y k, C.q (j y k) ≤ q y) :
    ∃ L : Pairing A B, (Continuous fun z : A × B ↦ L z.1 z.2) ∧
      ∀ x y, L x y = C.pair dg (i x) (j y) ∧
        ‖L x y‖ ≤ (∫ g, C.U g * spherical dk (C.ρ g) ∂dg) * p x * q y := by
  have hk (g : G) (x : A) (y : B) :
      Integrable (fun k ↦ C.pointwise i j g k x y) dk := by
    obtain ⟨_,h⟩ := R.majorant D hμ (hi x) (hj y)
    exact h.integrable_at g
  let T : G → Pairing A B := fun g ↦ integratePair (C.pointwise i j g) (hk g)
  have hm (x : A) (y : B) : AEStronglyMeasurable (fun g ↦ T g x y) dg :=
    (R.absolute D hμ (hi x) (hj y)).2.aestronglyMeasurable
  have ht (g : G) (x : A) (y : B) :
      ‖T g x y‖ ≤ C.U g * spherical dk (C.ρ g) * p x * q y := by
    change ‖∫ k, C.kernel (i x) (j y) g k ∂dk‖ ≤ _
    rw [spherical, ← integral_const_mul, ← integral_mul_const, ← integral_mul_const]
    apply norm_integral_le_of_norm_le
      ((((C.intρ g).norm.const_mul _).mul_const _).mul_const _)
    refine Eventually.of_forall fun k ↦ ?_
    rw [CompactModel.kernel, norm_mul]
    calc
      _ ≤ ‖C.ρ g k‖ * (C.U g * C.p (i x ((C.action g).move k)) * C.q (j y k)) :=
        mul_le_mul_of_nonneg_left (C.bound g _ _) (norm_nonneg _)
      _ ≤ ‖C.ρ g k‖ * (C.U g * p x * q y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left (hu x _) (C.nonneg g)) (hv y k)
          (apply_nonneg C.q _) (mul_nonneg (C.nonneg _) (apply_nonneg p x))) (norm_nonneg _)
      _ = _ := by ring
  obtain ⟨L,hL,h⟩ := integrate_dominated T hp hq
    (D.integrable hμ C.measU C.nonneg C.measρ) ht hm
  refine ⟨L,hL,fun x y ↦ ⟨(h x y).2.2,?_⟩⟩
  rw [(h x y).2.2]
  exact (norm_integral_le_integral_norm _).trans (h x y).2.1

end BMSZ.Analysis.Cutoff
