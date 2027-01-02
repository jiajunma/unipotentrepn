import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedDeltaModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedModulusPower
import CombUnipotent.LeviExtension.InducedNormalizeHaar
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedGradeModel
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedImageModel
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical Topology NNReal Matrix.Norms.Elementwise

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H]
  {J : Type} [Group J]

open InducedUnitary BMSZ.Orbit

/-- The lifted skew chart supplies the forward integral and half factor on the actual normalized compact model. -/
theorem levi_normalized_power (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ x, x ∈ Z ↔ radicalSlice l 2 C s x) (ρ : H →* (Matrix κ κ ℂ)) (hr : Continuous ρ) (L : Subgroup H) (P : Subgroup H) (hL : ∀ g, g ∈ L ↔ leviDiagonal l C s (ρ g)) (hP : ∀ g, g ∈ P ↔ leviParabolic l C s (ρ g)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) [DiscreteTopology {z : H // ρ z = 1}] (k : ℕ) (hk : 0 < k) (hcen : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ k = 1) (w : X × Z → H) (hw : ∀ a, ρ (w a) = radicalChart X Z a) (hloc : ∀ a : X × Z, ∃ f : X × Z → H, ContinuousAt f a ∧ ∀ᶠ x in 𝓝 a, ρ (f x) = radicalChart X Z x) [MeasurableSpace H] [BorelSpace H] [T2Space H] [SecondCountableTopology H] [LocallyCompactSpace P] (μ : Measure L) [SFinite μ] [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure X) [SFinite ν] [ν.IsAddHaarMeasure] (ξ : Measure Z) [SFinite ξ] [ξ.IsAddHaarMeasure] [LocallyCompactSpace H] (K : Subgroup H) [MeasurableSpace K] [BorelSpace K] [CompactSpace K] (hcl : IsClosed (P : Set H)) (cover : ∀ g : H, ∃ a : P, ∃ t : K, a.val * t.val = g) (dk : Measure K) [dk.IsHaarMeasure] [dk.IsMulRightInvariant] (dg : Measure H) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] : ∃ (q : L × (X × Z) ≃ₜ P) (A : L → (X × Z) ≃ₗ[ℝ] (X × Z)), (∀ x : L × (X × Z), (q x).val = x.1.val * radicalPower w k x.2) ∧ ((∀ t : L, ∀ a : X × Z, (A t a).1.val = leviSandwich (ρ t.val) (s (ρ t.val)) a.1.val ∧ (A t a).2.val = leviSandwich (ρ t.val) (s (ρ t.val)) a.2.val) ∧ (∀ t : L, ∀ a : X × Z, t.val * radicalPower w k a * t.val⁻¹ = radicalPower w k (A t a))) ∧ (leviChartMeasure μ (ν.prod ξ) q).IsHaarMeasure ∧ (∃ D : Decomposition P dk, (∀ p : P, D.δ p = |LinearMap.det (A (q.symm p).1).toLinearMap| ∧ Real.sqrt (D.δ p) = leviHalfFactor (A (q.symm p).1)) ∧ (∀ (g : H) (f : K → ℝ), Continuous f → (∫ t : K, |LinearMap.det (A (q.symm (D.q (t.val * g))).1).toLinearMap| * f (D.κ (t.val * g)) ∂dk) = ∫ t, f t ∂dk) ∧ (∀ (V : Action J) (W : Action H) (S : Sections D V W) (g : H) (t : K) (y : W.V), S.realize (W.act g y) t.val = (leviHalfFactor (A (q.symm (D.q (t.val * g))).1) : ℂ) • V.act (S.levi (D.q (t.val * g))) (S.realize y (D.κ (t.val * g)).val))) := by
  obtain ⟨q, A, hq, hA, hm, hpoint⟩ :=
    levi_modulus_power l hl C s hc hs hgC hgs hC hS X Z hX hZ ρ hr L P hL hP hp k hk hcen he w hw hloc μ ν ξ
  refine ⟨q, A, hq, hA, hm, ?_⟩
  exact levi_normalized_haar L P X Z q A K hcl cover dk dg (fun p => (hpoint p).1)

end BMSZ.Theory.LeviExtension
