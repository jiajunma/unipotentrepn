import CombUnipotent.Theory.JAMSRootSupport

/-! # Opposite weights and the separating diagonal -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open Module

theorem dagger_eigen {f : Family} {n : ℕ} {α : Module.Dual ℂ (matrixDiagonal f n)} {x : f.Lie n}
    (he : ∀ H : matrixDiagonal f n, ⁅H.val,x⁆ = α H • x)  :
    ∀ H : matrixDiagonal f n, ⁅H.val,dagger x⁆ = (-α) H • dagger x := by
  refine root_of_support (α := -α) (x := dagger x) ?_
  intro i j hij
  have hn : x.val j i ≠ 0 := by
    intro hzero
    apply hij
    change x.valᴴ i j = 0
    rw [Matrix.conjTranspose_apply, hzero, star_zero]
  have hα : α = entryWeight f j i :=
    weight_of_entry (i := j) (j := i) he hn
  have hsw : entryWeight f j i = -entryWeight f i j :=
    entryWeight_swap i j
  rw [hα, hsw, neg_neg]

theorem root_nonzero_regular {f : Family} {n : ℕ} {α : Module.Dual ℂ (matrixDiagonal f n)} {x :
    f.Lie n} (ha : α ≠ 0) (hx : x ≠ 0) (he : ∀ H : matrixDiagonal f n, ⁅H.val,x⁆ = α H • x)  :
    α ⟨regularDiagonal f n, regular_mem_diagonal f n⟩ ≠ 0 := by
  obtain ⟨i, j, hn⟩ := matrix_nonzero_entry hx
  have hα := weight_of_entry he hn
  by_cases hij : i = j
  · subst j
    rw [entryWeight_zero] at hα
    exact (ha hα).elim
  · rw [hα]
    exact entryWeight_separates hij

theorem root_entry_characterization {f : Family} {n : ℕ} {α : Module.Dual ℂ (matrixDiagonal f n)}
    {x : f.Lie n} (hx : x ≠ 0) (he : ∀ H : matrixDiagonal f n, ⁅H.val,x⁆ = α H • x)  :
    ∃ i j : Fin n, α = entryWeight f i j := by
  obtain ⟨i, j, hn⟩ := matrix_nonzero_entry hx
  exact ⟨i, j, weight_of_entry he hn⟩

end BMSZ.Theory.Paper.JAMS.Family
