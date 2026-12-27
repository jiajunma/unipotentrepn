import CombUnipotent.Analysis.QuaternionDoubledLeft
import CombUnipotent.Analysis.HeisenbergFormVolume

/-! # The full orthogonal member in the column polarization -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

def skewLinear : Blocks ≃ₗ[ℝ] Blocks where
  toFun := QFour.J
  invFun x := -QFour.J x
  left_inv x := by simp [QFour.J,QFour.J₂]
  right_inv x := by simp [QFour.J,QFour.J₂]
  map_add' x y := by simp [QFour.J,QFour.J₂,add_comm]
  map_smul' c x := by simp [QFour.J,QFour.J₂]

def skew := skewLinear.toContinuousLinearEquiv

theorem full_volume (g : QFour.G) : MeasurePreserving (QFour.act g) := by
  have h : MeasurePreserving (realizeLinear (QFour.act g)) := by
    apply volume_form _ (realizeLinear skew)
    intro x y
    obtain ⟨p,rfl⟩ := pack.surjective x
    obtain ⟨q,rfl⟩ := pack.surjective y
    simp only [linear_pack,pack_dot]
    exact QFour.preserves g p q
  have he : ⇑(QFour.act g) = pack.symm ∘ realizeLinear (QFour.act g) ∘ pack := by
    funext x
    simp only [Function.comp_apply,linear_pack,ContinuousLinearEquiv.symm_apply_apply]
  rw [he]
  exact (pack_vol.symm pack.toHomeomorph.toMeasurableEquiv).comp (h.comp pack_vol)

def orthogonal : Motion QFour.G where
  A := QFour.act
  B g := skew.symm.trans ((QFour.act g).trans skew)
  one := QFour.act_one
  mul := QFour.act_mul
  adj g p q := by
    obtain ⟨y,rfl⟩ := skew.surjective p
    simp only [ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply]
    have hc (x y : Blocks) : QFour.dot x y = QFour.dot y x := by
      simp only [QFour.dot,QMat.dot_comm x.1 y.1,QMat.dot_comm x.2 y.2]
    rw [hc,hc _ q]
    exact QFour.preserves g q y
  vol := full_volume
  cont x := QFour.act_cont.comp (continuous_id'.prodMk continuous_const)

theorem orth_compact (k : QFour.K) :
    (orthogonal.osc.atPoint k.val).UnitaryFrame ∧
      (orthogonal.osc.atPoint k.val).op (Vacuum.vector 16) = Vacuum.vector 16 :=
  orthogonal.isometry k.val (QFour.dot_compact k)

theorem adjoint_action (g : QFour.G) (x : Blocks) :
    skew.symm (orthogonal.B g x) = QFour.act g (skew.symm x) :=
  skew.symm_apply_apply _

theorem block_dual (h : Ostar × Ostar) (x : Blocks) :
    orthogonal.B (QFour.block h) x = (QMat.momentum h.1 x.1,QMat.momentum h.2 x.2) := by
  apply skew.symm.injective
  rw [adjoint_action,QFour.act_block]
  have he (y : Blocks) : skew.symm y =
      (QMat.reverseCol .orthogonal y.1,QMat.reverseCol .orthogonal y.2) := by
    change -QFour.J y = _
    simp [QFour.J,QFour.J₂,QMat.reverseCol,QMat.Form.axis,QMat.realAxis]
  simp only [he,QMat.reverse_momentum]


end BMSZ.Analysis.Principal.Model.Doubled
