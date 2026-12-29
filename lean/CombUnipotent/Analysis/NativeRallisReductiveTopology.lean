import CombUnipotent.Analysis.NativeRallisReductiveNext

/-! # Recovering the Fréchet topology from compact derivatives -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open ClassicalGroup.RallisRange.SourceNorms
open BMSZ.Analysis.Positive
open Closure
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)}
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace K] [FiniteDimensional ℝ R]
  {D : Fin n → E →L[ℂ] E} {p : Seminorm ℂ E}

theorem compact_topology (a : CW d π) (hd : ∀ i, Generates π (M.chart.d i) (D i))
    (hq : ∃ q : BMSZ.Howe.Scale.Controlled π, q.p = p)
    (hf : HasForm p) (hi : ∀ x, p x = 0 → x = 0) (hg : ExactCost d π p)
    (hT : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, p (casimir c D x) ≤ K * p x) :
    SmoothTopology (⇑π ∘ K.subtype) {p | Direction p} p := by
  obtain ⟨q,rfl⟩ := hq
  have h := first_test hd hf q.cont hg hT
  have := Moment.separating (X := E)
  have hn : ∀ U, (∀ i, Generates π (M.chart.d i) (U i)) →
      Next U (π := π) (fun t ↦ HasForm t.p ∧ Tested q.p (axes c D) t.p) := by
    intro U hu
    rw [unique_generators hu hd]
    exact compact_next a hd h
  constructor
  intro r hr
  obtain ⟨b,⟨_,s,c,hc,hs,ht⟩,C,hC,hb⟩ := cofinal
    (P := fun t ↦ HasForm t.p ∧ Tested q.p (axes c D) t.p)
    a hn q ⟨hf,Tested.base _ _⟩ hi r hr
  let e := s.equivFin
  refine ⟨s.card,fun i ↦ (e.symm i).val,C*c,mul_nonneg hC.le hc,
    fun i ↦ compact_word a hd (hs _ (e.symm i).prop),?_⟩
  intro x R hR ha
  rw [mul_assoc]
  refine (hb x).trans (mul_le_mul_of_nonneg_left (ht x R hR ?_) hC.le)
  intro T hT
  simpa only [Equiv.symm_apply_apply] using ha (e ⟨T,hT⟩)

end BMSZ.Analysis.OpenCell.Reductive
