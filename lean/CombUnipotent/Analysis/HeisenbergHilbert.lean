import CombUnipotent.Analysis.HeisenbergUnitary
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The induced unitary operators on L²

We extend the complex-linear isometries and their inverses from the
dense image of the Schwartz space. The identities for all vectors are
consequences of continuity and the identities on that image.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory

variable {l : ℕ}

abbrev Hilbert (l : ℕ) := Lp ℂ 2 (volume : Measure (Coord l))

def wave : Model l →ₗ[ℂ] Hilbert l :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap

theorem wave_dense : DenseRange (wave (l := l)) :=
  SchwartzMap.denseRange_toLpCLM (E := Coord l) (F := ℂ) (μ := volume) (p := 2) (by simp)

theorem wave_norm (u : Model l) : ‖wave u‖^2 = (pairing u u).re := by
  rw [← inner_eq]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (wave u)).symm

theorem wave_unit (l : ℕ) : ‖wave (Vacuum.vector l)‖ = 1 := by
  have h := wave_norm (Vacuum.vector l)
  rw [unit,Complex.one_re] at h
  nlinarith [norm_nonneg (wave (Vacuum.vector l))]

theorem wave_isometry (u v : Model l) (h : pairing u u = pairing v v) :
    ‖wave u‖ = ‖wave v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [wave_norm,wave_norm,h]

def unitaryRho (a : Point l) : Hilbert l ≃ₗᵢ[ℂ] Hilbert l :=
  (action a).toLinearEquiv.extendOfIsometry wave wave wave_dense wave_dense
    (fun u ↦ wave_isometry _ _ (rho_unitary a u u))

def unitaryScale (w : Coord l) : Hilbert l ≃ₗᵢ[ℂ] Hilbert l :=
  (intertwiner w).toLinearEquiv.extendOfIsometry wave wave wave_dense wave_dense
    (fun u ↦ wave_isometry _ _ (scale_unitary w u u))

@[simp] theorem unitaryRho_wave (a : Point l) (u : Model l) :
    unitaryRho a (wave u) = wave (rho a u) := by
  rw [unitaryRho,LinearEquiv.extendOfIsometry_eq]
  rfl

@[simp] theorem unitaryScale_wave (w : Coord l) (u : Model l) :
    unitaryScale w (wave u) = wave (scale w u) := by
  rw [unitaryScale,LinearEquiv.extendOfIsometry_eq]
  rfl

theorem unitary_mul (a b : Point l) (u : Hilbert l) :
    unitaryRho (a*b) u = unitaryRho a (unitaryRho b u) := by
  refine wave_dense.induction ?_ (isClosed_eq (unitaryRho (a*b)).continuous
    ((unitaryRho a).continuous.comp (unitaryRho b).continuous)) u
  rintro _ ⟨v,rfl⟩
  simp only [unitaryRho_wave,rho_mul]

theorem unitary_center (z : ℝ) (u : Hilbert l) :
    unitaryRho (Point.mk 0 0 z) u = chi z • u := by
  refine wave_dense.induction ?_ (isClosed_eq (unitaryRho (Point.mk 0 0 z)).continuous
    (show Continuous (fun u : Hilbert l ↦ chi z • u) by fun_prop)) u
  rintro _ ⟨v,rfl⟩
  simp only [unitaryRho_wave,rho_center,map_smul]

theorem unitary_add (w w' : Coord l) (u : Hilbert l) :
    unitaryScale (w+w') u = unitaryScale w (unitaryScale w' u) := by
  refine wave_dense.induction ?_ (isClosed_eq (unitaryScale (w+w')).continuous
    ((unitaryScale w).continuous.comp (unitaryScale w').continuous)) u
  rintro _ ⟨v,rfl⟩
  simp only [unitaryScale_wave,scale_add]

theorem unitary_covariance (w : Coord l) (a : Point l) (u : Hilbert l) :
    unitaryScale w (unitaryRho a u) = unitaryRho (diagonal w a) (unitaryScale w u) := by
  refine wave_dense.induction ?_ (isClosed_eq
    ((unitaryScale w).continuous.comp (unitaryRho a).continuous)
    ((unitaryRho (diagonal w a)).continuous.comp (unitaryScale w).continuous)) u
  rintro _ ⟨v,rfl⟩
  simp only [unitaryScale_wave,unitaryRho_wave,covariance]

theorem hilbert_coefficient (w : Coord l) (ζ : ℂ) (u v : Model l) :
    inner ℂ (wave v) (ζ • unitaryScale w (wave u)) = ∫ x, schrodinger w ζ u v x := by
  rw [unitaryScale_wave,← map_smul,← scale_coefficient]
  exact inner_eq _ _

end BMSZ.Analysis.Heisenberg
