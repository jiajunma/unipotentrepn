import CombUnipotent.Analysis.HeisenbergLine
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# The infinitesimal action in the corrected polarization

The generators are continuous operators on the Schwartz space. We
differentiate the one-parameter actions on each evaluated coefficient
and compare them with these operators.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real Finset

variable {l : ℕ}

def position (q : Coord l) : Model l →L[ℂ] Model l :=
  (√2 : ℂ) • (SchwartzMap.evalCLM ℂ (Coord l) ℂ q ∘L
    SchwartzMap.fderivCLM ℂ (Coord l) ℂ)

def momentum (p : Coord l) : Model l →L[ℂ] Model l :=
  ((√2 : ℂ) * Complex.I) • SchwartzMap.smulLeftCLM ℂ
    (fun x ↦ (dot p x : ℂ))

def annihilator (v : Coord l) : Model l →L[ℂ] Model l :=
  position v - Complex.I • momentum v

theorem dot_tempered (p : Coord l) : Function.HasTemperateGrowth (dot p) :=
  Function.HasTemperateGrowth.sum (s := univ) (f := fun i (x : Coord l) ↦ p i * x i)
    fun i _ ↦ (Function.HasTemperateGrowth.const (p i)).mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) i).hasTemperateGrowth

theorem position_apply (q : Coord l) (u : Model l) (x : Coord l) :
    position q u x = (√2 : ℂ) * fderiv ℝ u x q := rfl

theorem momentum_apply (p : Coord l) (u : Model l) (x : Coord l) :
    momentum p u x = (√2 : ℂ) * Complex.I * ((dot p x : ℂ) * u x) := by
  have h : Function.HasTemperateGrowth (fun y ↦ (dot p y : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (dot_tempered p)
  change ((√2 : ℂ) * Complex.I) * (SchwartzMap.smulLeftCLM ℂ
    (fun y ↦ (dot p y : ℂ)) u x) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply h,smul_eq_mul]

theorem annihilator_apply (v : Coord l) (u : Model l) (x : Coord l) :
    annihilator v u x = (√2 : ℂ) * (fderiv ℝ u x v + (dot v x : ℂ) * u x) := by
  change position v u x - Complex.I * momentum v u x = _
  rw [position_apply,momentum_apply]
  linear_combination - (√2 : ℂ) * (dot v x : ℂ) * u x * Complex.I_sq


def qline (v : Coord l) (t : ℝ) : Point l := ⟨t • v,0,0⟩
def pline (v : Coord l) (t : ℝ) : Point l := ⟨0,t • v,0⟩

@[simp] theorem qline_zero (v : Coord l) : qline v 0 = 1 := by
  simp [qline]
  rfl

@[simp] theorem pline_zero (v : Coord l) : pline v 0 = 1 := by
  simp [pline]
  rfl

theorem qline_add (v : Coord l) (s t : ℝ) :
    qline v (s+t) = qline v s * qline v t := by
  simp [qline,Point.mul_def,add_smul]

theorem pline_add (v : Coord l) (s t : ℝ) :
    pline v (s+t) = pline v s * pline v t := by
  simp [pline,Point.mul_def,add_smul]

theorem qline_apply (v : Coord l) (u : Model l) (x : Coord l) (t : ℝ) :
    rho (qline v t) u x = u (x + t • (√2 • v)) := by
  simp [rho_apply,qline,phase,smul_comm (√2 : ℝ) t]

theorem pline_apply (v : Coord l) (u : Model l) (x : Coord l) (t : ℝ) :
    rho (pline v t) u x = chi (√2 * (t * dot v x)) * u x := by
  simp [rho_apply,pline,phase,smul_dot]

theorem position_deriv (v : Coord l) (u : Model l) (x : Coord l) (t : ℝ) :
    HasDerivAt (fun s ↦ rho (qline v s) u x) (rho (qline v t) (position v u) x) t := by
  simp_rw [qline_apply,position_apply]
  have h := along u x (√2 • v) t
  rw [map_smul,Complex.real_smul] at h
  exact h

theorem momentum_deriv (v : Coord l) (u : Model l) (x : Coord l) (t : ℝ) :
    HasDerivAt (fun s ↦ rho (pline v s) u x) (rho (pline v t) (momentum v u) x) t := by
  have h := ((((hasDerivAt_id' t).mul_const (dot v x)).const_mul (√2)).ofReal_comp.mul_const
    Complex.I).cexp.mul_const (u x)
  simp_rw [pline_apply,momentum_apply,chi]
  convert h using 1
  simp only [one_mul,Complex.ofReal_mul]
  ring

theorem infinitesimal (v : Coord l) (u : Model l) (x : Coord l) :
    deriv (fun t ↦ rho (qline v t) u x) 0 -
      Complex.I * deriv (fun t ↦ rho (pline v t) u x) 0 = annihilator v u x := by
  rw [(position_deriv _ _ _ _).deriv,(momentum_deriv _ _ _ _).deriv,
    qline_zero,pline_zero,rho_one,rho_one]
  rfl

end BMSZ.Analysis.Heisenberg
