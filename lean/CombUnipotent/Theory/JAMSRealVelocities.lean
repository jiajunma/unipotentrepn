import CombUnipotent.Theory.JAMSRealEnveloping
import CombUnipotent.Theory.JAMSDifferentialUnique
import CombUnipotent.Theory.JAMSRealPaths

/-! # Real velocity coordinates in the original matrix path tests -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact
open scoped Matrix.Norms.Operator

theorem matrix_entries_velocity {G : Type} [Group G] [TopologicalSpace G] {M : Type} [NormedRing M]
    [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] {n : ℕ} {m : G → Mat n} (T : G →* M) (r : M →ₗ[ℝ]
    Mat n) (hm : ∀ g, m g = r (T g)) {c : ℝ → G} {x : M} (hx : HasDerivAt (T ∘ c) x 0) :
    ∀ a b, HasDerivAt (fun t ↦ m (c t) a b) (r x a b) 0 := by
  intro a b
  let L : M →ₗ[ℝ] ℂ :=
    { toFun := fun y ↦ r y a b
      map_add' := by
        intro y z
        simp [Matrix.add_apply]
      map_smul' := by
        intro s y
        simp [Matrix.smul_apply] }
  have h := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hx
  simp only [hm]
  exact h

theorem real_directions_span {G : Type} [Group G] [TopologicalSpace G] {f : Family} {n : ℕ} {R :
    Type} [LieRing R] {m : G → Mat n} (i : R →+ f.Lie n) (hi : Function.Surjective (pairExpansion
    i)) (hd : ∀ x, (i x).val ∈ directions m) :
    spansLie f m := by
  apply top_unique
  intro z _
  obtain ⟨⟨x, y⟩, hz⟩ := hi z
  have hx : i x ∈ Submodule.span ℂ {a : f.Lie n | a.val ∈ directions m} :=
    Submodule.subset_span (hd x)
  have hy : i y ∈ Submodule.span ℂ {a : f.Lie n | a.val ∈ directions m} :=
    Submodule.subset_span (hd y)
  rw [← hz]
  exact Submodule.add_mem _ hx (Submodule.smul_mem _ Complex.I hy)

end BMSZ.Theory.Paper.JAMS.Family
