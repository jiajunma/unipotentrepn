import CombUnipotent.Theory.GoodIntegralOscillatorFlip

/-! # The reflected oscillator in opposite adapted coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open RootDensity ActualMargins ClassicalSpace CompactFrame

namespace Opposite

variable {S T R : ClassicalGroup} {l m : ℕ}

namespace Change.Lift

variable {D : Change S T} (p : D.Lift) {P : Oscillator (R.G × S.G) l}
  {Q : Oscillator (R.G × T.G) l}
  (B : DualPair R.native.defining S.native.defining P)
  (C : DualPair R.native.defining T.native.defining Q)
  (M : Implementer l)

def move (p : D.Lift) : R.G × S.G →* R.G × T.G :=
  (MonoidHom.fst _ _).prod (p.elem.comp (MonoidHom.snd _ _))

theorem continuous_move : Continuous (p.move (R := R)) :=
  continuous_fst.prodMk (p.cont.comp continuous_snd)

def reflected (Q : Oscillator (R.G × T.G) l) : Oscillator (R.G × S.G) l where
  atPoint g := (Q.atPoint (p.move g)).reflect M
  one u := by rw [map_one,Implementer.reflect_op,Q.one,bar_bar,M.op.symm_apply_apply]
  mul g h u := by
    rw [map_mul,Implementer.reflect_op,Q.mul,
      Implementer.reflect_op,Implementer.reflect_op,M.op.apply_symm_apply,bar_bar]
  strong u := M.op.symm.continuous.comp (bar.continuous.comp
    ((Q.strong _).comp p.continuous_move))

theorem sym (g) (x) :
    Implementer.flipP l (M.sym (((p.reflected M Q).atPoint g).sym x)) =
      (Q.atPoint (p.move g)).sym (Implementer.flipP l (M.sym x)) := by
  change Implementer.flipP l (M.sym (M.sym.symm (Implementer.flipP l
    ((Q.atPoint (p.move g)).sym (Implementer.flipP l (M.sym x)))))) = _
  rw [M.sym.apply_symm_apply,Implementer.flip_flip]

theorem implements
    (hm : ∀ x z, Implementer.flipP l (M.sym (point x z)) =
      point ((D.motion R B.howe C.howe).phase B.basis C.basis x) (-z)) :
    Implements B.basis R.native.defining.data.rep S.native.defining.data.rep
      (p.reflected M Q) := by
  rintro ⟨a,g⟩ x z
  apply M.sym.injective
  apply (Implementer.flipP l).injective
  rw [p.sym,hm,hm,C.implements]
  exact congrArg (fun w ↦ point w (-z)) ((D.motion R B.howe C.howe).action
    B.basis C.basis (D.action R p B.howe C.howe a g) x).symm

theorem vacuum (hu : M.UnitaryFrame) (g : R.G × S.G) :
    (p.reflected M Q).vacuum g = conj (Q.vacuum (p.move g)) := by
  rw [Oscillator.vacuum_eq,Oscillator.vacuum_eq]
  exact (Q.atPoint (p.move g)).reflect_value M hu

end Change.Lift
end Opposite
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
