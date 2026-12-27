import CombUnipotent.Analysis.QuaternionDoubledSwitch
import CombUnipotent.Analysis.QuaternionFourBlock

/-! # Polarized actions in paired quaternionic blocks -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

abbrev Aut := Blocks ≃L[ℝ] Blocks

def realizeLinear (A : Aut) := pack.symm.trans (A.trans pack)

theorem linear_pack (A : Aut) (q : Blocks) :
    realizeLinear A (pack q) = pack (A q) := by simp [realizeLinear]

theorem linear_volume {A : Aut} (h : MeasurePreserving A) :
    MeasurePreserving (realizeLinear A) :=
  pack_vol.comp (h.comp (pack_vol.symm pack.toHomeomorph.toMeasurableEquiv))

theorem linear_isometry {A : Aut} (h : ∀ x, QFour.dot (A x) (A x) = QFour.dot x x) :
    MeasurePreserving A := by
  have he : MeasurePreserving (realizeLinear A) := by
    apply volume_orthogonal
    intro x
    obtain ⟨q,rfl⟩ := pack.surjective x
    rw [linear_pack,pack_dot,pack_dot,h]
  have heq : ⇑A = pack.symm ∘ (realizeLinear A) ∘ pack := by
    funext x
    simp only [Function.comp_apply,linear_pack,ContinuousLinearEquiv.symm_apply_apply]
  rw [heq]
  exact (pack_vol.symm pack.toHomeomorph.toMeasurableEquiv).comp (he.comp pack_vol)

variable {G : Type*} [Group G] [TopologicalSpace G]

structure Motion (G : Type*) [Group G] [TopologicalSpace G] where
  A : G → Aut
  B : G → Aut
  one : ∀ x, A 1 x = x
  mul : ∀ g h x, A (g*h) x = A g (A h x)
  adj : ∀ g p q, QFour.dot (B g p) (A g q) = QFour.dot p q
  vol : ∀ g, MeasurePreserving (A g)
  cont : ∀ x, Continuous fun g ↦ A g x

namespace Motion
variable (M : Motion G)

def action : Polarized G 16 where
  motion g := {
    base := realizeLinear (M.A g)
    fiber := realizeLinear (M.B g)
    adj p q := by
      obtain ⟨x,rfl⟩ := pack.surjective p
      obtain ⟨y,rfl⟩ := pack.surjective q
      rw [linear_pack,linear_pack,pack_dot,pack_dot,M.adj]
    volume_base := linear_volume (M.vol g)
  }
  one x := by
    obtain ⟨q,rfl⟩ := pack.surjective x
    simp only [linear_pack,M.one]
  mul g h x := by
    obtain ⟨q,rfl⟩ := pack.surjective x
    simp only [linear_pack,M.mul]
  cont x := by
    obtain ⟨q,rfl⟩ := pack.surjective x
    simp only [linear_pack]
    exact pack.continuous.comp (M.cont q)

variable [IsTopologicalGroup G]

def osc := M.action.oscillator

theorem sym_point (g : G) (q p : Blocks) (z : ℝ) :
    (M.osc.atPoint g).sym (point q p z) = point (M.A g q) (M.B g p) z := by
  change Point.mk (realizeLinear (M.A g) (pack q)) (realizeLinear (M.B g) (pack p)) z = _
  rw [linear_pack,linear_pack]
  rfl

theorem isometry (g : G)
    (h : ∀ x y, QFour.dot (M.A g x) (M.A g y) = QFour.dot x y) :
    (M.osc.atPoint g).UnitaryFrame ∧ (M.osc.atPoint g).op (Vacuum.vector 16) = Vacuum.vector 16 := by
  apply M.action.orthogonal
  intro x y
  obtain ⟨q,rfl⟩ := pack.surjective x
  obtain ⟨p,rfl⟩ := pack.surjective y
  change dot (realizeLinear (M.A g) (pack q)) (realizeLinear (M.A g) (pack p)) = _
  rw [linear_pack,linear_pack,pack_dot,pack_dot,h]

end Motion


end BMSZ.Analysis.Principal.Model.Doubled
