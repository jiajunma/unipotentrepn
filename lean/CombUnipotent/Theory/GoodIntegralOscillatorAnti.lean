import CombUnipotent.Theory.GoodIntegralOscillatorReflect

/-! # The opposite vacuum character determines an antilinear intertwiner -/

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

attribute [local instance] ClassicalGroup.locally

def anti (M : Implementer l) : Model l ≃L⋆[ℂ] Model l where
  toFun u := bar (M.op u)
  invFun v := M.op.symm (bar v)
  left_inv u := by simp
  right_inv v := by simp
  map_add' u v := by simp
  map_smul' z u := by rw [map_smul,bar_smul]; rfl
  continuous_toFun := bar.continuous.comp M.op.continuous
  continuous_invFun := M.op.symm.continuous.comp bar.continuous

theorem reflects (g : R.G × S.G) (x : Model l) :
    anti M (((p.reflected M Q).atPoint g).op x) =
      (Q.atPoint (p.move g)).op (anti M x) := by
  change bar (M.op (((Q.atPoint (p.move g)).reflect M).op x)) = _
  rw [Implementer.reflect_op,M.op.apply_symm_apply,bar_bar]
  rfl

include B in
theorem identified (h : Fock.Matching R.sig S.sig)
    (U : Oscillator (R.G × S.G) l)
    (hu : Implements B.basis R.native.defining.data.rep S.native.defining.data.rep U)
    (he : ∀ a ∈ R.native.K, ∀ b ∈ S.native.K, P.vacuum (a,b) = U.vacuum (a,b))
    (g : R.G × S.G) (x : Model l) : (P.atPoint g).op x = (U.atPoint g).op x := by
  have hd := ClassicalRoots.Native.Extension.matching_copies h
  let F := R.native.motion S.native hd B.basis
  exact F.unique R.onto S.onto P U B.implements hu he g x

include B C in
theorem operator :
    ∃ M : Implementer l, M.op (Vacuum.vector l) = Vacuum.vector l ∧ M.UnitaryFrame ∧
      Implements B.basis R.native.defining.data.rep S.native.defining.data.rep
        (p.reflected M Q) := by
  obtain ⟨N,hv,hu,hm⟩ := (D.motion R B.howe C.howe).operator B.basis C.basis
  exact ⟨N,hv,hu,p.implements B C N hm⟩

include B C in
theorem intertwiner (h : Fock.Matching R.sig S.sig)
    (e : ∀ a ∈ R.native.K, ∀ b ∈ S.native.K,
      P.vacuum (a,b) = conj (Q.vacuum (a,p.elem b))) :
    ∃ E : Model l ≃L⋆[ℂ] Model l, E (Vacuum.vector l) = Vacuum.vector l ∧
      ∀ g x, E ((P.atPoint g).op x) = (Q.atPoint (p.move g)).op (E x) := by
  obtain ⟨M,hv,hu,hm⟩ := p.operator B C
  have he : ∀ a ∈ R.native.K, ∀ b ∈ S.native.K,
      P.vacuum (a,b) = (p.reflected M Q).vacuum (a,b) :=
    fun a ha b hb ↦ (e a ha b hb).trans (p.vacuum (Q := Q) M hu (a,b)).symm
  refine ⟨anti M,?_,fun g x ↦ ?_⟩
  · change bar (M.op (Vacuum.vector l)) = _
    rw [hv,bar_vector]
  have hq := identified B h (p.reflected M Q) hm he g x
  exact (congrArg (anti M) hq).trans (p.reflects (Q := Q) M g x)

end Change.Lift
end Opposite
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
