import CombUnipotent.Analysis.NativeRallisReductiveBound
import CombUnipotent.Analysis.NativeRallisSourceDyadic

/-! # Cofinality for seminorms closed under the generators -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open ClassicalGroup.RallisRange.SourceNorms
open scoped Classical SchwartzMap

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)}
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace K] [FiniteDimensional ℝ R]
  {P : BMSZ.Howe.Scale.Controlled π → Prop}

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [CompactSpace K] [FiniteDimensional ℝ R] in
theorem CW.generators (a : CW d π) :
    ∃ D : Fin n → E →L[ℂ] E, ∀ i, Generates π (M.chart.d i) (D i) :=
  a.axis_generators (by rw [IsUniformAddGroup.rightUniformSpace_eq]; infer_instance)

theorem cofinal (a : CW d π)
    (h : ∀ D, (∀ j, Generates π (M.chart.d j) (D j)) → Next D P)
    (p : BMSZ.Howe.Scale.Controlled π) (hp : P p) (hi : ∀ x, p.p x = 0 → x = 0)
    (q : Seminorm ℂ E) (hq : Continuous q) :
    ∃ r, P r ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, q x ≤ C * r.p x := by
  obtain ⟨t,ht⟩ := a.controlled q hq
  obtain ⟨D,hD⟩ := a.generators
  let T := ContinuousLinearMap.id ℂ E
  have hx : FixedBounds T p t D :=
    fixed_bound M.chart.axes a hD T Function.injective_id (fun _ _ ↦ rfl) p hi t
  have hy := polynomial_bound a a.strong T (fun _ _ ↦ rfl) p t hD hx
  obtain ⟨r,hr,C,hC,hb⟩ := (h D hD).recovers M.chart a.strong hD p t hp hy
  exact ⟨r,hr,C,hC,fun x ↦ (ht x).trans (hb x)⟩

end BMSZ.Analysis.OpenCell.Reductive
