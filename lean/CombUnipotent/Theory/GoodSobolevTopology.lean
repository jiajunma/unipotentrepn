import CombUnipotent.Theory.GoodSobolevOpen

/-! # Recovering the topology of all compact words from a countable subfamily -/

noncomputable section

namespace BMSZ.Theory.GoodSobolev
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Analysis.OpenCell Analysis.OpenCell.Closure Analysis.OpenCell.Compact
open Filter Topology
open scoped InnerProductSpace

variable {E H ι : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (j : E →L[ℂ] H)
  (D : ι → E →L[ℂ] E)

variable [IsUniformAddGroup E] [ContinuousSMul ℂ E] [FirstCountableTopology E]
  [CompleteSpace E] [CompleteSpace H] [Countable ι]

theorem topology (h : Skew j D) (hj : DenseRange j) (hi : Function.Injective j)
    (hl : Lifts j D) {J : Type*} (q : J → Seminorm ℂ E) (hq : ∀ i, Continuous (q i))
    (he : ∀ w, ∃ i, q i = (normA j).comp (op D w).toLinearMap) :
    WithSeminorms q := by
  have hp := withSeminorms_pi (fun _ : List ι ↦ norm_withSeminorms ℂ H)
  have ht := (inducing j D h hj hi hl).withSeminorms hp
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  apply le_antisymm
  · refine le_iInf fun i ↦ tendsto_iff_comap.mp ?_
    simpa only [map_zero] using (hq i).tendsto 0
  refine le_trans ?_ (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _ |>.mp ht).symm.le
  apply le_iInf
  intro w
  obtain ⟨i,hi⟩ := he w.1
  apply iInf_le_of_le i
  rw [hi]
  exact le_rfl

variable {G : Type*} {S : G → E →L[ℂ] E} {P : Set (ℝ → G)}

omit [IsUniformAddGroup E] [ContinuousSMul ℂ E] [FirstCountableTopology E]
  [CompleteSpace E] [Countable ι] in
theorem word (hw : ∀ i, Word S P (D i)) (w : List ι) : Word S P (op D w) := by
  induction w with
  | nil => exact .identity
  | cons i w h => exact .comp (hw i) h

theorem seminorms (h : Skew j D) (hj : DenseRange j) (hi : Function.Injective j)
    (hl : Lifts j D) (hw : ∀ i, Word S P (D i)) :
    WithSeminorms (fun T : {T // Word S P T} ↦ (normA j).comp T.val.toLinearMap) := by
  apply topology j D h hj hi hl
  · intro T
    exact (j.continuous.comp T.val.continuous).norm
  intro w
  exact ⟨⟨_,word D hw w⟩,rfl⟩

end BMSZ.Theory.GoodSobolev
