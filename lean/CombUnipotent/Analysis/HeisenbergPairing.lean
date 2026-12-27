import CombUnipotent.Analysis.HeisenbergNormal
import CombUnipotent.Analysis.LiftModel
import CombUnipotent.Analysis.PrincipalPhase

/-! # The oscillator coefficient and its two intertwining identities -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory Real
open scoped InnerProductSpace

variable {l : ℕ}

def bar : Model l →L[ℝ] Model l :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap

@[simp] theorem bar_apply (u : Model l) (x : Coord l) : bar u x = star (u x) := rfl

@[simp] theorem bar_bar (u : Model l) : bar (bar u) = u := by
  ext x
  simp

theorem bar_smul (a : ℂ) (u : Model l) : bar (a • u) = star a • bar u := by
  ext x
  simp

@[simp] theorem bar_vector (l : ℕ) : bar (Vacuum.vector l) = Vacuum.vector l := by
  ext x
  rw [bar_apply,Vacuum.vector_apply,Complex.star_def,Complex.conj_ofReal]

theorem pairing_wave (u v : Model l) : pairing u v = ⟪wave v,wave u⟫_ℂ :=
  (inner_eq v u).symm

theorem wave_cont : Continuous (wave (l := l)) :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).continuous

namespace Implementer

variable (T : Implementer l)

def dual : Model l →L[ℂ] Model l where
  toFun u := bar (T.op (bar u))
  map_add' := by intros; simp
  map_smul' := by intros; simp [bar_smul]
  cont := by fun_prop

@[simp] theorem bar_dual (v : Model l) : bar (T.dual v) = T.op (bar v) :=
  bar_bar _

def coeff : Pairing (Model l) (Model l) :=
  LinearMap.mk₂ ℂ (fun u v ↦ pairing (T.op u) (bar v))
    (by intros; simp only [pairing_wave,map_add,inner_add_right])
    (by intros; simp only [pairing_wave,map_smul,inner_smul_right,smul_eq_mul])
    (by intros; simp only [pairing_wave,map_add,inner_add_left])
    (by intros; simp [pairing_wave,bar_smul,inner_smul_left])

theorem coeff_apply (u v : Model l) : T.coeff u v = pairing (T.op u) (bar v) := rfl

end Implementer

/-- Smooth model on a fixed Schwartz space, with a continuous orbit
map there. The Cartan data are imposed separately on the underlying
symplectic action. -/
structure Oscillator (G : Type*) [Group G] [TopologicalSpace G] (l : ℕ) where
  atPoint : G → Implementer l
  one : ∀ u, (atPoint 1).op u = u
  mul : ∀ g h u, (atPoint (g*h)).op u = (atPoint g).op ((atPoint h).op u)
  strong : ∀ u, Continuous fun g ↦ (atPoint g).op u

namespace Oscillator

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  (A : Oscillator G l)

def coeff (g : G) := (A.atPoint g).coeff

theorem coeff_continuous (u v : Model l) : Continuous fun g ↦ A.coeff g u v := by
  simp only [coeff,Implementer.coeff_apply,pairing_wave]
  exact continuous_const.inner (wave_cont.comp (A.strong u))

theorem move_right (g h : G) (u v : Model l) :
    A.coeff (g*h) u v = A.coeff h u ((A.atPoint g⁻¹).dual v) := by
  simp only [coeff,Implementer.coeff_apply,Implementer.bar_dual]
  rw [← (A.atPoint g).iso ((A.atPoint h).op u),← A.mul,← A.mul,mul_inv_cancel,A.one]

def move (W : Oscillator (G × H) l) : Move W.coeff 1 where
  left g := (W.atPoint (g,1)).op.toContinuousLinearMap
  right g := (W.atPoint (g,1)⁻¹).dual
  first g h u v := by
    simp only [coeff,Implementer.coeff_apply,ContinuousLinearEquiv.coe_coe,← W.mul]
    simp
  second g h u v := by
    simpa using W.move_right (g,1) (1,h) u v

end Oscillator
end BMSZ.Analysis.Heisenberg
