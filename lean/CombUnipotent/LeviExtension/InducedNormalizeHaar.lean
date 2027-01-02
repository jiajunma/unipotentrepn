import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedDeltaModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedNormalizeDet
import CombUnipotent.LeviExtension.InducedNormalizeRoot
import CombUnipotent.LeviExtension.InducedNormalizeAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical Topology NNReal Matrix.Norms.Elementwise

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H]
  {J : Type} [Group J]

open InducedUnitary BMSZ.Orbit

/-- The compact integral and normalized action use the same Haar decomposition. -/
theorem levi_normalized_haar [MeasurableSpace H] [BorelSpace H] [T2Space H] [SecondCountableTopology H] [LocallyCompactSpace H] (L : Subgroup H) (P : Subgroup H) [LocallyCompactSpace P] (X Z : Submodule ℝ (Matrix κ κ ℂ)) (q : L × (X × Z) ≃ₜ P) (A : L → (X × Z) ≃ₗ[ℝ] (X × Z)) (K : Subgroup H) [MeasurableSpace K] [BorelSpace K] [CompactSpace K] (hcl : IsClosed (P : Set H)) (cover : ∀ g : H, ∃ a : P, ∃ t : K, a.val * t.val = g) (dk : Measure K) [dk.IsHaarMeasure] [dk.IsMulRightInvariant] (dg : Measure H) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] (hh : ∀ p : P, modularCharacter p = leviDetFactor (A (q.symm p).1)) : ∃ D : Decomposition P dk, (∀ p : P, D.δ p = |LinearMap.det (A (q.symm p).1).toLinearMap| ∧ Real.sqrt (D.δ p) = leviHalfFactor (A (q.symm p).1)) ∧ (∀ (g : H) (f : K → ℝ), Continuous f → (∫ t : K, |LinearMap.det (A (q.symm (D.q (t.val * g))).1).toLinearMap| * f (D.κ (t.val * g)) ∂dk) = ∫ t, f t ∂dk) ∧ (∀ (V : Action J) (W : Action H) (S : Sections D V W) (g : H) (t : K) (y : W.V), S.realize (W.act g y) t.val = (leviHalfFactor (A (q.symm (D.q (t.val * g))).1) : ℂ) • V.act (S.levi (D.q (t.val * g))) (S.realize y (D.κ (t.val * g)).val)) := by
  obtain ⟨D, hδ⟩ := InducedUnitary.haar_exists hcl cover dk dg
  have hd : ∀ p : P, D.δ p = (leviDetFactor (A (q.symm p).1) : ℝ) := by
    intro p
    exact (hδ p).trans (congrArg NNReal.toReal (hh p))
  refine ⟨D, ?_, ?_, ?_⟩
  · intro p
    exact ⟨levi_normalized_det L P X Z q A K dk D hd p,
      (levi_normalized_root L P X Z q A K dk D hd p).1⟩
  · intro g f hf
    have hdet := levi_normalized_det L P X Z q A K dk D hd
    simpa only [hdet] using (D.jac g f hf)
  · intro V W S g t y
    exact levi_normalized_action L P X Z q A K dk D hd V W S g t y

end BMSZ.Theory.LeviExtension
