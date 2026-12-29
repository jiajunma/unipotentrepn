import CombUnipotent.Analysis.NativeRallisReductiveWord
import CombUnipotent.Analysis.NativeRallisReductiveMajorant

/-! # Compact tests are closed under all first derivatives -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open ClassicalGroup.RallisRange.SourceNorms
open BMSZ.Analysis.Positive
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E} [IsTopologicalGroup G] [FiniteDimensional ℝ R] {p : Seminorm ℂ E}

omit [FirstCountableTopology E] [CompleteSpace E] in
theorem product_test (a : CW d π) (hd : ∀ i, Generates π (M.chart.d i) (D i))
    (h : ∀ X, Tested p (axes c D) (fun x ↦ p (infinitesimal c D X x)))
    {T : E →L[ℂ] E} (hT : CompactProduct (axes c D) T) (X : c.lie) :
    Tested p (axes c D) (fun x ↦ p (T (infinitesimal c D X x))) := by
  have := Moment.separating (X := E)
  induction hT generalizing X with
  | id => exact h X
  | @step T ht i ih =>
    let Y := c.bracketReal (c.a i.val) X
    refine (((ih X).pre i).add (ih Y)).mono fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply,axes,bracket a.strong hd i.val X,map_add]
    exact map_add_le_add p _ _

omit [FirstCountableTopology E] [CompleteSpace E] in
theorem compact_next (a : CW d π) (hd : ∀ i, Generates π (M.chart.d i) (D i))
    (h : ∀ X, Tested p (axes c D) (fun x ↦ p (infinitesimal c D X x))) :
    Next D (π := π) (fun q ↦ HasForm q.p ∧ Tested p (axes c D) q.p) := by
  have := Moment.separating (X := E)
  rintro t ⟨ht,hs⟩
  have hf (i) : HasForm (first t.p D i) := by
    cases i with
    | none => exact ht
    | some i => exact ht.comp (D i).toLinearMap
  have hb (i) : Tested p (axes c D) (first t.p D i) := by
    cases i with
    | none => exact hs
    | some i =>
      change Tested p (axes c D) (fun x ↦ t.p (D i x))
      apply hs.dominates (Y := D i)
      intro T hT
      have hb := product_test a hd h hT (c.a i)
      rwa [infinitesimal_axis] at hb
  obtain ⟨r,hr,he⟩ := HasForm.sum hf
  obtain ⟨b,he',hw⟩ := increase M.chart a.strong hd t r he
  refine ⟨b,⟨?_,?_⟩,hw⟩
  · rw [he']; exact hr
  rw [he']
  exact (Tested.sum Finset.univ (v := fun i ↦ ⇑(first t.p D i)) hb).mono fun x ↦
    sqrt_sum_bound (p := first t.p D) he x _ (fun _ ↦ le_rfl)

end BMSZ.Analysis.OpenCell.Reductive
