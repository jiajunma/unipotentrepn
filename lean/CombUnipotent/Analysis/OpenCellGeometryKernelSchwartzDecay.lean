import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzCompact

/-! # Zeroth-order decay under Schwartz induction -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
variable {G H S U D : Type*} [Group G] [Group H] [Group S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {A : G → U →L[ℝ] U} {B : H →* (D →L[ℝ] D)} {ι : G →* H} {η : S →* H}

/-- Only the polynomially weighted function bounds in the definition of
Schwartz functions on H will be needed, not the derivative bounds. -/
def Decays (B : H →* (D →L[ℝ] D)) (u : H → ℂ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ h, size B h ^ n * ‖u h‖ ≤ C

def Polynomial (B : H →* (D →L[ℝ] D)) (η : S →* H) (θ : S → ℂ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ s, ‖θ s‖ ≤ C * size B (η s) ^ d

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace H]
  {θ : S → ℂ} {u : H → ℂ}

namespace Blocks
variable (P : Blocks A B ι η)

include P in
theorem majorant (hp : IsProperMap (graph B)) {y : X → H} (hy : Continuous y)
    (hθ : Polynomial B η θ) (hu : Decays B u) (n k : ℕ) :
    ∃ C : ℝ, ∀ g x s,
      height A g ^ n * ‖θ s * u (argument ι η y g x s)‖ ≤
        C * (size B (η s) ^ k)⁻¹ := by
  obtain ⟨K,L,hK,hL,h⟩ := P.compact_bound hp hy
  obtain ⟨d,T,hT,ht⟩ := hθ
  obtain ⟨R,hr⟩ := hu (n + 2*(d+k))
  refine ⟨(T * K^n * L^(d+k)) * R,fun g x s ↦ ?_⟩
  let z := argument ι η y g x s
  obtain ⟨h₁,h₂⟩ := h g x s
  have hs := size_pos B (η s)
  have hz := size_pos B z
  have hg := height_pos A g
  rw [le_mul_inv_iff₀ (pow_pos hs _),norm_mul]
  calc
    _ ≤ height A g ^ n * (T * size B (η s)^d * ‖u z‖) * size B (η s)^k := by
      unfold z
      gcongr
      exact ht s
    _ = T * height A g ^ n * size B (η s)^(d+k) * ‖u z‖ := by rw [pow_add]; ring
    _ ≤ T * (K * size B z)^n * (L * size B z^2)^(d+k) * ‖u z‖ := by
      gcongr
    _ = T * K^n * L^(d+k) * (size B z ^ (n + 2*(d+k)) * ‖u z‖) := by
      rw [mul_pow,mul_pow,pow_add _ n,pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hr z) (by positivity)

end Blocks
end Packing
end BMSZ.Analysis.OpenCell.Induction
