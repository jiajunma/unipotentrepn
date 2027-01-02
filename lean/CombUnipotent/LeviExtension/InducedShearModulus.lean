import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedShearProduct
import CombUnipotent.LeviExtension.InducedShearAbsolute
import CombUnipotent.LeviExtension.InducedShearModel
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedCoverModel
import CombUnipotent.LeviExtension.InducedImageModel
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology

variable {E W : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]
  {κ ι H : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Group H]

/-- The chart determinant gives the full frame modulus for every element of the lifted parabolic. -/
theorem levi_frame_modulus [TopologicalSpace H] (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ z : Z, radicalGrade l 2 z.val) (ρ : H →* (Matrix κ κ ℂ)) (L P : Subgroup H) (q : L × (X × Z) ≃ₜ P) (k : ℕ) (hk : 0 < k) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (hq : ∀ y : L × (X × Z), (q y).val = y.1.val * radicalPower w k y.2) (s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hs : ∀ t : L, s (ρ t.val) * ρ t.val = 1) (A : L → (X × Z) ≃ₗ[ℝ] (X × Z)) (ha : ∀ t : L, ∀ r : X × Z, (A t r).1.val = leviSandwich (ρ t.val) (s (ρ t.val)) r.1.val ∧ (A t r).2.val = leviSandwich (ρ t.val) (s (ρ t.val)) r.2.val) (b : Module.Basis ι ℝ (X × Z)) (N : ι → Matrix κ κ ℂ) (hn : ∀ i, N i = radicalTangent X Z (b i)) (ho : ∀ i j, realFrameEntry (N i) (N j) = if i = j then 1 else 0) (K : Subgroup H) [MeasurableSpace K] (dk : Measure K) (D : Decomposition P dk) (hd : ∀ p : P, D.δ p = |LinearMap.det (A (q.symm p).1).toLinearMap|) (p : P) : D.δ p = |(Matrix.of fun i j => realFrameEntry (N i) (ρ p.val * N j * ρ p.val⁻¹)).det| := by
  have h := levi_frame_product l hl X Z hp hx hz ρ L P q k hk w hw hq p
  have hJ : ρ (q.symm p).1.val * radicalChart X Z (q.symm p).2 * ρ p.val⁻¹ = 1 := by
    rw [← h, ← map_mul, mul_inv_cancel, map_one]
  rw [hd p, h]
  exact (levi_frame_absolute l hl X Z hp hx hz (ρ (q.symm p).1.val)
    (s (ρ (q.symm p).1.val)) (hs (q.symm p).1) (A (q.symm p).1)
    (ha (q.symm p).1) (q.symm p).2 (ρ p.val⁻¹) hJ b N hn ho).symm

end BMSZ.Theory.LeviExtension
