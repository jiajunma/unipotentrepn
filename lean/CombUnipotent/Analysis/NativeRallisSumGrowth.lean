import CombUnipotent.Analysis.StarCompactFamily
import CombUnipotent.Howe.InjectiveLength

/-! # Uniform moderate growth for the finite family of diagonal actions -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open MeasureTheory QuotientDual StarExact.Decay _root_.BMSZ.Analysis.SectionTen.Moment
open InductionStep InductionStep.ClassicalGroup Symplectic.RadialGrowth
open StarExact.IntegralTests BMSZ.Howe.Scale
open scoped Classical ContDiff

namespace HarishChandra
variable {G J : Type} {X : J → Type}
  [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)] [∀ j, TopologicalSpace (X j)]

theorem sum_growth [Fintype J] {w : G → ℝ} {t : ∀ j, G → X j →L[ℂ] X j}
    (hw : ∀ g, 1 ≤ w g) (h : ∀ j, Symplectic.RadialGrowth.Uniform w (t j)) :
    Symplectic.RadialGrowth.Uniform w (piAct t) := by
  intro p hp
  let f (j) := ContinuousLinearMap.single ℂ X j
  let e (j) := ContinuousLinearMap.proj (R := ℂ) (φ := X) j
  choose k q hq hle using fun j ↦ h j (p.comp (f j).toLinearMap) (hp.comp (f j).continuous)
  let r (j) := (q j).comp (e j).toLinearMap
  have hs (x : ∀ j, X j) (s : Finset J) : (∑ j ∈ s, r j) x = ∑ j ∈ s, r j x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,← ih]
      rfl
  let n := Finset.univ.sup k
  refine ⟨n, ∑ j, r j, ?_, fun g x ↦ ?_⟩
  · exact (show (⇑(∑ j, r j)) = fun x ↦ ∑ j, r j x from funext fun x ↦ hs x _).symm ▸
      (continuous_finsetSum _ fun j _ ↦ (hq j).comp (e j).continuous)
  have he : ∑ j, f j (t j g (x j)) = piAct t g x := by
    simp only [f,ContinuousLinearMap.single_apply]
    exact Finset.univ_sum_single (fun j ↦ t j g (x j))
  rw [hs, Finset.mul_sum, ← he]
  grw [Finset.map_sum_le_sum]
  apply Finset.sum_le_sum
  intro j _
  exact (hle j g (x j)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (hw g) (Finset.le_sup (f := k) (Finset.mem_univ j))) (apply_nonneg _ _))

end HarishChandra
end BMSZ.Analysis.SectionTen
