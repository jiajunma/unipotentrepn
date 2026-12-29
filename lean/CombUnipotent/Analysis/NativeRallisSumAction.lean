import CombUnipotent.Analysis.NativeRallisSumGrowth

/-! # The componentwise action on a finite family of smooth modules -/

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

def familyAction [Group G] (t : ∀ j, G →* (X j →L[ℂ] X j)) :
    G →* ((∀ j, X j) →L[ℂ] (∀ j, X j)) where
  toFun := piAct fun j ↦ ⇑(t j)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    funext j
    change t j 1 (x j) = x j
    rw [map_one]
    rfl
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    funext j
    change t j (g*h) (x j) = t j g (t j h (x j))
    rw [map_mul]
    rfl

theorem single_action [Group G] (t : ∀ j, G →* (X j →L[ℂ] X j)) (j : J) (g : G) (x : X j) :
    ContinuousLinearMap.single ℂ X j (t j g x) =
      familyAction t g (ContinuousLinearMap.single ℂ X j x) := by
  funext l
  change Pi.single j (t j g x) l = t l g (Pi.single j x l)
  by_cases e : l = j
  · subst l
    simp
  simp [Pi.single_eq_of_ne e]

variable {A : ClassicalGroup} [Fintype J] {t : ∀ j, A.G →* (X j →L[ℂ] X j)}

theorem sum_smooth (a : ∀ j, SmoothModerate A (t j)) :
    SmoothModerate A (familyAction t) := by
  let : ∀ j, UniformSpace (X j) := fun _ ↦ IsTopologicalAddGroup.rightUniformSpace _
  have : ∀ j, IsUniformAddGroup (X j) := fun _ ↦ isUniformAddGroup_of_addCommGroup
  have : ∀ j, CompleteSpace (X j) := fun j ↦ (a j).complete
  have : ∀ j, PolynormableSpace ℂ (X j) := fun j ↦ (a j).poly
  have : ∀ j, T2Space (X j) := fun j ↦ (a j).separated
  have : ∀ j, FirstCountableTopology (X j) := fun j ↦ (a j).count
  refine ⟨inferInstance, inferInstance, inferInstance, ?_,
    fun x ↦ continuous_pi fun j ↦ (a j).strong (x j), ?_,
    sum_growth (t := fun j ↦ ⇑(t j)) (weight_one _) (fun j ↦ (a j).growth)⟩
  · rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  intro p hp x L
  let f (j) := ContinuousLinearMap.single ℂ X j
  have he (r : ℝ) : ∑ j, f j (t j (p r) (x j)) = familyAction t (p r) x := by
    simp only [f,ContinuousLinearMap.single_apply]
    exact Finset.univ_sum_single (fun j ↦ t j (p r) (x j))
  simp_rw [← he, map_sum]
  exact ContDiff.sum fun j _ ↦ (a j).smooth _ hp _ (L.comp (f j))

end HarishChandra
end BMSZ.Analysis.SectionTen
