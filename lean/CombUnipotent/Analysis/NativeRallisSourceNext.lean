import CombUnipotent.Howe.TraceChart
import CombUnipotent.Analysis.NativeRallisSourceCommutator

/-! # The compact tests form a cofinal differential family -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polar.Lie Theory.GoodOscillator Theory.GoodIntegral.Generation
open _root_.BMSZ.Analysis.Positive

variable {A : ClassicalGroup} (d : A.CoverData) (u : CartanAxes A.space A.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : A.G →* (E →L[ℂ] E)} (w : WeakAction (S := A) π)
  {p : Seminorm ℂ E}

theorem compact_next (a : CasselmanWallach d π)
    (h : ∀ X, Tested p (axes d u w) (fun x ↦ p (infinitesimal d w X x)))
    (D : Fin (BMSZ.Howe.Scale.rank A) → E →L[ℂ] E)
    (hd : ∀ i, Generates π ((coordinates d).d i) (D i)) :
    Next D (π := π) (fun q ↦ HasForm q.p ∧ Tested p (axes d u w) q.p) := by
  rintro t ⟨ht,hs⟩
  have hf (i) : HasForm (first t.p D i) := by
    cases i with
    | none => exact ht
    | some i => exact ht.comp (D i).toLinearMap
  have hb (i) : Tested p (axes d u w) (first t.p D i) := by
    cases i with
    | none => exact hs
    | some i =>
      change Tested p (axes d u w) (fun x ↦ t.p (D i x))
      apply hs.dominates (Y := D i)
      intro T hT
      have he (x : E) : D i x = infinitesimal d w (realBasis A i) x :=
        LinearMap.congr_fun (chart_generator w hd i) x
      simp_rw [he]
      exact product_test d u w h hT _
  obtain ⟨r,hr,he⟩ := HasForm.sum hf
  obtain ⟨b,he',hw⟩ := increase (coordinates d) a.strong hd t r he
  refine ⟨b,⟨?_,?_⟩,hw⟩
  · rw [he']; exact hr
  rw [he']
  exact (Tested.sum Finset.univ (v := fun i ↦ ⇑(first t.p D i)) hb).mono fun x ↦
    sqrt_sum_bound (p := first t.p D) he x _ (fun _ ↦ le_rfl)

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
