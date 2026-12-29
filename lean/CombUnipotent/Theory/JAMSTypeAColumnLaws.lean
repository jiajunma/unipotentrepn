import CombUnipotent.Theory.JAMSTypeAColumn

/-! # Real scalars, Lie brackets and complex coordinates in the type A column map -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.GoodOscillator
open Filter Topology
open scoped Matrix.Norms.Operator

theorem typeA_column_smul {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M :
    Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) (V : Submodule ℝ
    M) (hr : ∀ g, T g - T g⁻¹ ∈ V) (he : Exponentials T V) {n : ℕ} (r : M →ₗ[ℝ] Mat n) (a : ℝ) (x :
    matrixRealLie T V hr he) :
    typeAColumn T V hr he r (a • x) = (a : ℂ) • typeAColumn T V hr he r x := by
  apply Subtype.ext
  change r (a • x.val) = (a : ℂ) • r x.val
  rw [map_smul]
  exact (IsScalarTower.algebraMap_smul ℂ a (r x.val)).symm

theorem typeA_column_bracket {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M :
    Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) (V : Submodule ℝ
    M) (hr : ∀ g, T g - T g⁻¹ ∈ V) (he : Exponentials T V) {n : ℕ} (r : M →ₗ[ℝ] Mat n) (hmul : ∀ x
    y, r (x * y) = r x * r y) (x y : matrixRealLie T V hr he) :
    typeAColumn T V hr he r ⁅x,y⁆ = ⁅typeAColumn T V hr he r x, typeAColumn T V hr he r y⁆ := by
  apply Subtype.ext
  change r (x.val * y.val - y.val * x.val) = r x.val * r y.val - r y.val * r x.val
  rw [map_sub, hmul, hmul]

theorem typeA_column_pair {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M :
    Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) (V : Submodule ℝ
    M) (hr : ∀ g, T g - T g⁻¹ ∈ V) (he : Exponentials T V) {n : ℕ} (r : M →ₗ[ℝ] Mat n) (hp :
    Function.Bijective (fun p : V × V ↦ r p.1.val + Complex.I • r p.2.val)) :
    Function.Bijective (pairExpansion (typeAColumn T V hr he r)) := by
  constructor
  · intro a b h
    exact hp.1 (congrArg Subtype.val h)
  · intro z
    obtain ⟨p, hp'⟩ := hp.2 z.val
    exact ⟨p, Subtype.ext hp'⟩

end BMSZ.Theory.Paper.JAMS.Family
