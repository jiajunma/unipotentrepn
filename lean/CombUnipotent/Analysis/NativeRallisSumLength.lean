import CombUnipotent.Analysis.NativeRallisSliceImages
import CombUnipotent.Analysis.NativeRallisSumAction

/-! # Casselman--Wallach stability for the family action used in doubling -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open MeasureTheory QuotientDual StarExact.Decay _root_.BMSZ.Analysis.SectionTen.Moment
open InductionStep InductionStep.ClassicalGroup Symplectic.RadialGrowth
open StarExact.IntegralTests BMSZ.Howe.Scale
open scoped Classical ContDiff

namespace HarishChandra
variable {G J : Type} {X : J → Type}
  [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)] [∀ j, TopologicalSpace (X j)]
  [∀ j, IsTopologicalAddGroup (X j)]
  {A : ClassicalGroup} {d : A.CoverData} [Fintype J] {t : ∀ j, A.G →* (X j →L[ℂ] X j)}

theorem family_length (a : ∀ j, CasselmanWallach d (t j)) :
    CasselmanWallach d (familyAction t) := by
  have b := sum_smooth fun j ↦ (a j).toSmoothModerate
  have := b.poly
  have := b.separated
  obtain ⟨D⟩ := smooth_differential b d
  let i := A.native.K.subtype
  let f (j) := ContinuousLinearMap.single ℂ X j
  let e (j) := ContinuousLinearMap.proj (R := ℂ) (φ := X) j
  let M (j) := (finiteSpace i (t j)).map (f j).toLinearMap
  have h (j) : LengthOn i D (M j) := by
    obtain ⟨B,hB⟩ := (a j).length
    refine hB.image (f j) ?_ (single_action t j) D
    intro x y hxy
    simpa [f] using congrFun hxy j
  have ht := LengthOn.finite_sum Finset.univ M h
  have he : (⨆ j ∈ Finset.univ, M j) = finiteSpace i (familyAction t) := by
    refine le_antisymm ht.stable.1 ?_
    intro x hx
    have hsum : ∑ j, f j (x j) = x := by
      simp only [f,ContinuousLinearMap.single_apply]
      exact Finset.univ_sum_single x
    rw [← hsum]
    apply Submodule.sum_mem
    intro j hj
    apply (le_iSup₂ (f := fun j _ ↦ M j) j hj : M j ≤ ⨆ j ∈ Finset.univ, M j)
    have hp : ∀ g y, e j (familyAction t g y) = t j g (e j y) := fun _ _ ↦ rfl
    exact ⟨_, FiniteOrbit.map (e j) hp hx, rfl⟩
  rw [he] at ht
  exact ⟨b,D,ht.full⟩

end HarishChandra
end BMSZ.Analysis.SectionTen
