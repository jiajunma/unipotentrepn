import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import CombUnipotent.LeviExtension.InducedHomePower
import CombUnipotent.LeviExtension.InducedProductFamily
import CombUnipotent.LeviExtension.InducedProductPair
import CombUnipotent.LeviExtension.InducedProductLaw
import CombUnipotent.LeviExtension.InducedProductUnit
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedImageModel
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E]

/-- The real power chart has both required translation identities on all sheets. -/
theorem levi_product_translate (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (ρ : H →* (Matrix κ κ ℂ)) (hr : Continuous ρ) (L : Subgroup H) (P : Subgroup H) (hL : ∀ g, g ∈ L ↔ leviDiagonal l C s (ρ g)) (hP : ∀ g, g ∈ P ↔ leviParabolic l C s (ρ g)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) [DiscreteTopology {z : H // ρ z = 1}] (k : ℕ) (hk : 0 < k) (hcen : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ k = 1) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (hloc : ∀ a : X × Z, ∃ f : X × Z → H, ContinuousAt f a ∧ ∀ᶠ x in 𝓝 a, ρ (f x) = radicalChart X Z x) : ∃ (q : L × (X × Z) ≃ₜ P) (A : L → (X × Z) ≃ₗ[ℝ] (X × Z)), (∀ x : L × (X × Z), (q x).val = x.1.val * radicalPower w k x.2) ∧ ((∀ t : L, ∀ a : X × Z, (A t a).1.val = leviSandwich (ρ t.val) (s (ρ t.val)) a.1.val ∧ (A t a).2.val = leviSandwich (ρ t.val) (s (ρ t.val)) a.2.val) ∧ (∀ t : L, ∀ a : X × Z, t.val * radicalPower w k a * t.val⁻¹ = radicalPower w k (A t a))) ∧ (∀ p : P, ∃ (k : L) (a : (X × Z)), p = q (k,a) ∧ Continuous (fun t : L => (A t).symm a) ∧ (∀ x : L × (X × Z), p * q x = q (k * x.1, (fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2)) ((A x.1).symm a) x.2)) ∧ (∀ x : L × (X × Z), q x * p = q (x.1 * k, (fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2)) ((A k).symm x.2) a))) := by
  obtain ⟨q, hq⟩ := levi_home_power l hl C s hc hs hgC hgs hC hS X Z hX hZ ρ hr L P hL hP hp k hk hcen he w hw hloc
  obtain ⟨A, hA⟩ := levi_product_family l C s hc hs hgs hC hS X Z hX hZ ρ L hL k hcen he w hw
  refine ⟨q, A, hq, hA, ?_⟩
  exact levi_product_pair L P q (radicalPower w k) hq
    (fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2))
    (levi_product_law l hl C s X Z hX hZ hp ρ k hk hcen he w hw hloc)
    A hA.2 (levi_product_unit X Z hp)

end BMSZ.Theory.LeviExtension
