import CombUnipotent.Analysis.SchwartzScalar

/-! # Transport of the direct sum across a change of frame -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

open TensorIdentification

variable {l m n : ℕ} {G Y H L : Type*} [Group G] [Group Y] [Group H] [Group L]
  [TopologicalSpace G] [TopologicalSpace Y] [TopologicalSpace H] [TopologicalSpace L]
  (R : Implementer n) (O : Oscillator L n)

def change : Oscillator L n where
  atPoint g := (R.trans (O.atPoint g)).trans R.undo
  one x := by
    change R.op.symm ((O.atPoint 1).op (R.op x)) = _
    rw [O.one,R.op.symm_apply_apply]
  mul g h x := by
    change R.op.symm ((O.atPoint (g*h)).op (R.op x)) =
      R.op.symm ((O.atPoint g).op (R.op (R.op.symm ((O.atPoint h).op (R.op x)))))
    rw [R.op.apply_symm_apply,O.mul]
  strong x := R.op.symm.continuous.comp (O.strong (R.op x))

theorem change_vacuum (h : R.op (Vacuum.vector n) = Vacuum.vector n) (g : L) :
    (change R O).vacuum g = O.vacuum g := by
  rw [Oscillator.vacuum_eq,Oscillator.vacuum_eq,← R.iso]
  change pairing (R.op (R.op.symm ((O.atPoint g).op (R.op (Vacuum.vector n))))) _ = _
  rw [R.op.apply_symm_apply,h]

variable {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m}
  {P : Oscillator (L × H) n} {j : G →* L} {ι : Y →* L}
  {X : Product l m ≃L[ℂ] Model n}

theorem undo_change (h : Splits X (change R P) B C j ι) :
    Splits (X.trans R.op) P B C j ι := by
  refine ⟨fun u v ↦ (wave_isometry _ _ (R.iso _ _)).trans (h.norm u v),fun g y a x z ↦ ?_⟩
  have he := h.act g y a x z
  exact (R.op.apply_symm_apply _).symm.trans (congrArg R.op he)

end BMSZ.Analysis.Heisenberg.Kernel
