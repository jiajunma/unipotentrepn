import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedShearModulus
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

/-- The actual parabolic curve satisfies the punctured determinant test in the frame derivative. -/
theorem levi_frame_punctured [TopologicalSpace H] (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ z : Z, radicalGrade l 2 z.val) (ρ : H →* (Matrix κ κ ℂ)) (L P : Subgroup H) (q : L × (X × Z) ≃ₜ P) (k : ℕ) (hk : 0 < k) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (hq : ∀ y : L × (X × Z), (q y).val = y.1.val * radicalPower w k y.2) (s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hs : ∀ t : L, s (ρ t.val) * ρ t.val = 1) (A : L → (X × Z) ≃ₗ[ℝ] (X × Z)) (ha : ∀ t : L, ∀ r : X × Z, (A t r).1.val = leviSandwich (ρ t.val) (s (ρ t.val)) r.1.val ∧ (A t r).2.val = leviSandwich (ρ t.val) (s (ρ t.val)) r.2.val) (b : Module.Basis ι ℝ (X × Z)) (N : ι → Matrix κ κ ℂ) (hn : ∀ i, N i = radicalTangent X Z (b i)) (ho : ∀ i j, realFrameEntry (N i) (N j) = if i = j then 1 else 0) (K : Subgroup H) [MeasurableSpace K] (dk : Measure K) (D : Decomposition P dk) (hd : ∀ p : P, D.δ p = |LinearMap.det (A (q.symm p).1).toLinearMap|) (p : ℝ → P) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), D.δ (p t) = |(adjointFrameCurve N (fun t => ρ (p t).val) (fun t => ρ (p t).val⁻¹) t).det| := by
  apply Filter.Eventually.of_forall
  intro t
  simpa only [adjointFrameCurve] using
    levi_frame_modulus l hl X Z hp hx hz ρ L P q k hk w hw hq s hs A ha b N hn ho K dk D hd (p t)

end BMSZ.Theory.LeviExtension
