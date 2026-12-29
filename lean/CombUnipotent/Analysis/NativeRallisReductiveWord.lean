import CombUnipotent.Analysis.NativeRallisReductiveTests

/-! # Compact words in the original representation -/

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

def compactLine (d : Geometry M K) (i : c.KAxis) (t : ℝ) : K :=
  ⟨M.chart.d i.val t,d.lifts i.val i.property t⟩

theorem line_direction (d : Geometry M K) (i : c.KAxis) : Direction (compactLine d i) := by
  have hd : Direction (M.chart.d i.val) := M.chart.dir (axis i.val)
  exact ⟨hd.cont.subtype_mk _,Subtype.ext hd.zero,fun s t ↦ Subtype.ext (hd.add s t)⟩

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}

theorem motion_derivative (a : CW d π) (hd : ∀ i, Generates π (M.chart.d i) (D i)) (i : Fin n) (x : E) :
    Tendsto (delta (fun t ↦ π (M.chart.d i t) x)) atTop (𝓝 (D i x)) := by
  have := Moment.separating (X := E)
  have hp : Direction (M.chart.d i) := M.chart.dir (axis i)
  have hs := a.weak_on (M.chart.d i) hp
  obtain ⟨T,hT⟩ := hs.derivative
  have he : D i x = T x := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    have hu := direction_derivative (σ := π) hp hs hT x L 0
    rw [hp.zero,map_one,one_apply_eq_self] at hu
    exact (test_zero hd i x L).unique hu
  rw [he]
  exact hT x

theorem compact_word (a : CW d π) (hd : ∀ i, Generates π (M.chart.d i) (D i)) {T : E →L[ℂ] E}
    (hT : CompactProduct (axes c D) T) :
    Word (⇑π ∘ K.subtype) {p | Direction p} T := by
  induction hT with
  | id => exact .identity
  | step _ i ih =>
    exact .comp ih (.derivative (p := compactLine d i)
      (line_direction d i) (motion_derivative a hd i.val))

end BMSZ.Analysis.OpenCell.Reductive
