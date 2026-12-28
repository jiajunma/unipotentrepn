import CombUnipotent.Theory.SiegelDistributionRestrict

/-! # Transporting the original oscillator by a vacuum-preserving rotation -/

noncomputable section

namespace BMSZ.Theory.SiegelDistribution
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open ClassicalSpace CompactFrame
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {n : ℕ} (F : Adapted C n) (k : K n)

theorem rotate_vec (x : Phase n) :
    (F.coordinates (U k)).symm (inc x) = F.vec ((U k).symm x) := by
  apply (F.coordinates (U k)).injective
  rw [LinearEquiv.apply_symm_apply,Adapted.value,LinearIsometryEquiv.apply_symm_apply]

theorem inverse_turn (x : Phase n) : (U k).symm (turn n x) = turn n ((U k).symm x) := by
  apply (U k).injective
  rw [LinearIsometryEquiv.apply_symm_apply,CompactFrame.comm,
    LinearIsometryEquiv.apply_symm_apply]

def rotate : Adapted C n where
  e := (F.coordinates (U k)).symm
  real x := by rw [rotate_vec,F.fixed]
  quarter x := by rw [rotate_vec,rotate_vec,inverse_turn,F.vec_turn]
  metric x y := by
    rw [rotate_vec,rotate_vec,← F.inner,LinearIsometryEquiv.inner_map_map]

theorem rotate_act (g : C.realGroup) (x : Phase n) :
    (rotate F k).act g x = U k (F.act g ((U k).symm x)) := by
  apply (rotate F k).injective
  rw [Adapted.act_vec]
  change g.val ((F.coordinates (U k)).symm (inc x)) =
    (F.coordinates (U k)).symm (inc (U k _))
  rw [rotate_vec,rotate_vec,LinearIsometryEquiv.symm_apply_apply,F.act_vec]

def turnModel := (CompactFrame.oscillator n).atPoint k

def moved (T : Implementer n) := ((turnModel k).undo.trans T).trans (turnModel k)

theorem moved_value (T : Implementer n) : (moved k T).value = T.value := by
  have hh : (turnModel k).op (Vacuum.vector n) = Vacuum.vector n := action_fixed k
  have hi : (turnModel k).op.symm (Vacuum.vector n) = Vacuum.vector n :=
    (turnModel k).op.symm_apply_eq.mpr hh.symm
  change Heisenberg.pairing ((turnModel k).op (T.op ((turnModel k).op.symm _))) _ = _
  rw [hi]
  simpa only [hh, Implementer.value] using (turnModel k).iso (T.op (Vacuum.vector n)) (Vacuum.vector n)

theorem moved_implements (g : C.realGroup) (hd : C.d = -1) (T : Implementer n)
    (h : ∀ x t, T.sym (point x t) = point (F.act g x) t) :
    ((rotate F k).canonical g hd).Implements (moved k T) := by
  intro a
  obtain ⟨x,t,rfl⟩ := point_surj a
  obtain ⟨y,rfl⟩ := (U k).surjective x
  rw [Adapted.canonical_point,rotate_act,LinearIsometryEquiv.symm_apply_apply]
  change (turnModel k).sym (T.sym ((turnModel k).sym.symm _)) = _
  have ht (v : Phase n) : (turnModel k).sym (point v t) = point (U k v) t :=
    oscillator_point k v t
  rw [← ht y,MulEquiv.symm_apply_apply,h,ht]

end BMSZ.Theory.SiegelDistribution
