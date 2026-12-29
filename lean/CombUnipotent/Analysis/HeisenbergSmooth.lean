import CombUnipotent.Analysis.HeisenbergLines

/-!
# Smoothness of the full Heisenberg orbit map

Moving in a straight line in exponential coordinates contributes a
central correction to the infinitesimal Schrödinger operators.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open scoped ContDiff

variable {l : ℕ}

/-- Smoothness in the scalar tests of the locally convex topology. -/
def Smooth {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (T : Point l → F →L[ℂ] F) : Prop :=
  ∀ u, ∀ L : F →L[ℂ] ℂ, ContDiff ℝ ∞ fun a ↦ L (T (coordinates l a) u)

def central (a v : Parameters l) := v.2.2 + dot a.2.1 v.1 - dot v.2.1 a.1

theorem line_coordinates (a v : Parameters l) (t : ℝ) :
    coordinates l (a + t • v) = Point.mk 0 0 (t * central a v) *
      (coordinates l a * rayPoint v.1 v.2.1 t) := by
  simp only [Point.mul_def,coordinates,Equiv.coe_fn_mk,rayPoint,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,zero_add,dot_zero,zero_dot,smul_dot,dot_smul,central,smul_eq_mul]
  congr 1
  ring

theorem generator_add (q p r s : Coord l) (u : Model l) :
    generator (q+r) (p+s) u = generator q p u + generator r s u := by
  ext x
  simp only [generator,add_apply,position_apply,momentum_apply,map_add,add_dot,Complex.ofReal_add]
  ring

theorem generator_smul (q p : Coord l) (u : Model l) (r : ℝ) :
    generator (r • q) (r • p) u = r • generator q p u := by
  ext x
  simp only [generator,add_apply,position_apply,momentum_apply,map_smul,smul_dot,
    Complex.ofReal_mul,smul_apply,Complex.real_smul]
  ring

def differential (u : Model l) (L : Model l →L[ℂ] ℂ) (a : Parameters l) :
    Parameters l →L[ℝ] ℂ := LinearMap.toContinuousLinearMap {
  toFun v := L (rho (coordinates l a) (generator v.1 v.2.1 u)) +
    (central a v : ℂ) * Complex.I * L (rho (coordinates l a) u)
  map_add' v w := by
    simp only [Prod.fst_add,Prod.snd_add,generator_add,map_add,central,dot_add,add_dot,
      Complex.ofReal_sub,Complex.ofReal_add]
    ring
  map_smul' r v := by
    simp only [Prod.smul_fst,Prod.smul_snd,generator_smul,central,dot_smul,smul_dot,
      RingHom.id_apply,smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
    rw [← Complex.coe_smul,map_smul,map_smul]
    simp only [Complex.real_smul,smul_eq_mul]
    ring }

theorem differential_apply (u : Model l) (L : Model l →L[ℂ] ℂ) (a v : Parameters l) :
    differential u L a v = L (rho (coordinates l a) (generator v.1 v.2.1 u)) +
      (central a v : ℂ) * Complex.I * L (rho (coordinates l a) u) := rfl

theorem line_derivative (u : Model l) (L : Model l →L[ℂ] ℂ) (a v : Parameters l) :
    HasDerivAt (fun t : ℝ ↦ L (rho (coordinates l (a + t • v)) u))
      (differential u L a v) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const (central a v)).ofReal_comp.mul_const
    Complex.I).cexp
  have g := ray_test v.1 v.2.1 u (L.comp (rho (coordinates l a))) 0
  have hz : rayPoint v.1 v.2.1 0 = 1 := by simp [rayPoint]; rfl
  simp_rw [line_coordinates,rho_mul,rho_center,map_smul,smul_eq_mul]
  rw [differential_apply]
  simpa only [chi,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul,hz,rho_one,
    ContinuousLinearMap.comp_apply,Pi.mul_def,add_comm] using h.mul g

theorem central_smooth (v : Parameters l) : ContDiff ℝ ∞ fun a ↦ (central a v : ℂ) := by
  have h : ContDiff ℝ ∞ fun a ↦ central a v := by
    unfold central dot
    fun_prop
  exact Complex.ofRealCLM.contDiff.comp h

theorem orbit_continuous (u : Model l) :
    Continuous fun a ↦ rho (coordinates l a) u := by
  have hh := (rho_joint (l := l)).comp ((continuous_id (X := Parameters l)).prodMk
    (continuous_const (y := u)))
  exact hh

theorem orbit_derivative (u : Model l) (L : Model l →L[ℂ] ℂ) (a : Parameters l) :
    HasFDerivAt (fun b ↦ L (rho (coordinates l b) u)) (differential u L a) a := by
  refine derivative_from_lines (D := differential u L) ?_ (line_derivative u L) a
  have h (w : Model l) : Continuous fun b ↦ L (rho (coordinates l b) w) :=
    L.continuous.comp (orbit_continuous w)
  apply continuous_clm_apply.mpr
  intro v
  simp_rw [differential_apply]
  exact (h _).add (((central_smooth v).continuous.mul continuous_const).mul (h _))

theorem rho_smooth : Smooth (rho (l := l)) := by
  intro u L
  apply contDiff_infty.mpr
  intro n
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact L.continuous.comp (orbit_continuous u)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨fun a ↦ (orbit_derivative u L a).differentiableAt,fun he ↦ by simp at he,fun v ↦ ?_⟩
    simp_rw [(orbit_derivative u L _).fderiv,differential_apply]
    exact (ih _).add ((((contDiff_infty.mp (central_smooth v)) n).mul contDiff_const).mul (ih u))

end BMSZ.Analysis.Heisenberg
