import CombUnipotent.Analysis.PositiveHilbertTensor
import CombUnipotent.Analysis.QuotientDualCoordinates
import CombUnipotent.Analysis.SymplecticQuotient

/-! # The actual oscillator model in the positive tensor construction -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory TensorIdentification

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {l : ℕ}

theorem conjugation_dense : DenseRange (conjugation (l := l)) :=
  Function.Surjective.denseRange (fun u ↦ ⟨bar u,bar_bar u⟩)

theorem wave_injective : Function.Injective (wave (l := l)) :=
  SchwartzMap.injective_toLp (E := Coord l) (F := ℂ) (p := 2) (by simp) volume

def smoothWave : Model l ≃ₗ[ℂ] LinearMap.range (wave (l := l)) :=
  LinearEquiv.ofInjective wave wave_injective

theorem smoothWave_inv (y : LinearMap.range (wave (l := l))) :
    wave (smoothWave.symm y) = y :=
  congrArg Subtype.val (smoothWave.apply_symm_apply y)

namespace Oscillator

def hilbert (A : Oscillator G l) : Positive.Bridge G (Model l) (Hilbert l) where
  embed := wave
  dense := wave_dense
  op g := (A.atPoint g).op.toLinearEquiv
  one := A.one
  mul := A.mul
  norm g u := wave_isometry _ _ ((A.atPoint g).iso u u)
  cont u := wave_cont.comp (A.strong u)

theorem wave_coeff (A : Oscillator G l) (x y : Model l) (g : G) :
    Positive.coeff A.hilbert.act (wave x) (wave y) g = A.coeff g y (bar x) := by
  refine (A.hilbert.coefficient x y g).trans ?_
  rw [coeff,Implementer.coeff_apply,bar_bar,pairing_wave]
  rfl

def pull (A : Oscillator H l) (q : G →* H) (hq : Continuous q) : Oscillator G l where
  atPoint g := A.atPoint (q g)
  one u := by rw [map_one,A.one]
  mul g h u := by rw [map_mul,A.mul]
  strong u := (A.strong u).comp hq

def second (A : Oscillator (H × G) l) : Oscillator G l :=
  A.pull (MonoidHom.inr H G) (continuous_const.prodMk continuous_id)

theorem bar_target (A : Oscillator (H × G) l) (h : H) (u : Model l) :
    conjugation ((Symplectic.target A).act h u) = (Symplectic.target A).dual h (conjugation u) := by
  change bar ((A.atPoint (h,1)).op u) = bar ((A.atPoint (h⁻¹,1)⁻¹).op (bar (bar u)))
  simp

end Oscillator
end BMSZ.Analysis.Heisenberg
