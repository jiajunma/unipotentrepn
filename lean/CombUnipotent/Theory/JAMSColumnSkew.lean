import CombUnipotent.Theory.JAMSColumnCoordinates

/-! # The infinitesimal form equation in column coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Orbit

theorem column_skew_iff {n : ℕ} (B : LinearMap.BilinForm ℂ (Fin n → ℂ)) (F : Module.End ℂ (Fin n →
    ℂ)) :
    LinearMap.toMatrix' F ∈ skewAdjointMatricesLieSubalgebra B.toMatrix' ↔ ∀ x y, B (F x) y + B
      x (F y) = 0 := by
  rw [AdjointSpace.mem_skew_iff]
  rw [← B.toMatrix'_compLeft F, ← map_neg LinearMap.toMatrix' F,
    ← B.toMatrix'_compRight (-F)]
  constructor
  · intro h x y
    have h' : B.compLeft F = B.compRight (-F) :=
      LinearMap.BilinForm.toMatrix'.injective h
    have h'' : B (F x) y = B x ((-F) y) :=
      congrArg (fun f : LinearMap.BilinForm ℂ (Fin n → ℂ) => f x y) h'
    rw [show (-F) y = -(F y) by simp, map_neg] at h''
    exact eq_neg_iff_add_eq_zero.mp h''
  · intro h
    have h' : B.compLeft F = B.compRight (-F) := by
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change B (F x) y = B x ((-F) y)
      rw [show (-F) y = -(F y) by simp, map_neg]
      exact eq_neg_iff_add_eq_zero.mpr (h x y)
    exact congrArg (fun f : LinearMap.BilinForm ℂ (Fin n → ℂ) => f.toMatrix') h'

end BMSZ.Theory.Paper.JAMS.Family
