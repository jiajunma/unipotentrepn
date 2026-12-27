import CombUnipotent.Analysis.OscillatorWeightsTensor

/-!
# Using full spectra in the Schrödinger estimate

This file interfaces with InModel and treats the two multiplicity conventions
as well as the boundary cases. The positive parameters come from a matching
of the full eigenvalue lists. No numerical exponent is required as input.
-/

noncomputable section
namespace BMSZ.Analysis.Weights
open Finset Real MeasureTheory

variable {n m l c z z' : ℕ} {I J K : Type*}
  {a : I → ℝ} {b : J → ℝ} {t : Coord n} {r : Coord m} {w : Coord l}

/-- Multiplicities in the complex defining representation. -/
def copies : Kind → ℕ
  | .Cstar | .Dstar => 2
  | _ => 1

theorem copies_eq (s : Kind) : (copies s : ℝ) = s.mult := by
  cases s <;> norm_num [copies,Kind.mult]

theorem copies_dual (s : Kind) : copies s.dual = copies s := by cases s <;> rfl

theorem Spectrum.empty_iff [Fintype I] (s : Spectrum c z t a) (hc : 0 < c) :
    Fintype.card I = 0 ↔ n = 0 ∧ z = 0 := by
  rw [s.dim]
  simp [mul_eq_zero,hc.ne']

theorem Spectrum.psi_zero [Fintype I] (s : Spectrum c z (0 : Coord n) a) : eigenPsi a = 1 := by
  rw [s.psi_eq]
  simp [psi]

theorem Spectrum.psi_quaternionic [Fintype I] (s : Spectrum 2 z t a) :
    eigenPsi a = ∏ i, (cosh (t i / 2) ^ 2)⁻¹ := by
  rw [s.psi_eq,psi]
  apply prod_congr rfl
  intro i _
  rw [Real.rpow_neg (cosh_pos _).le,rpow_natCast]

theorem Symplectic.empty_iff [Fintype I] [Fintype J] (h : Symplectic a b w) :
    l = 0 ↔ Fintype.card I = 0 ∨ Fintype.card J = 0 := by
  simpa [mul_eq_zero] using (show 2*l = 0 ↔ Fintype.card I * Fintype.card J = 0 by rw [h.dim])

/-- The joint exponent read directly from the two eigenvalue lists. -/
theorem Symplectic.exponent [Fintype I] [Fintype J] (h : Symplectic a b w)
    (s : Spectrum c z t a) (s' : Spectrum c z' r b) :
    -(∑ i, w i) / 2 = joint ((c : ℝ) / 2) ((c : ℝ)^2)
      (Fintype.card I) (Fintype.card J) t r := by
  rw [h.weightSum_dim s s',weightSum_joint]

theorem Symplectic.quaternionic [Fintype I] [Fintype J] (h : Symplectic a b w)
    (s : Spectrum 2 z t a) (s' : Spectrum 2 z' r b) :
    -(∑ i, w i) / 2 =
      -(Fintype.card J : ℝ) * mass t - Fintype.card I * mass r + 4 * mixed t r := by
  rw [h.exponent s s',joint]
  norm_num

/-- A trivial Cartan parameter may still come from a positive-dimensional space. -/
theorem Symplectic.right_zero [Fintype I] [Fintype J] (h : Symplectic a b w)
    (s : Spectrum c z t a) (s' : Spectrum c z' (0 : Coord m) b) :
    ∑ i, w i = (c : ℝ) * Fintype.card J * mass t := by
  have he := h.exponent s s'
  simp only [joint,mixed,Pi.zero_apply,abs_zero,min_eq_right (abs_nonneg (_:ℝ)),sum_const_zero,
    show mass (0 : Coord m) = 0 by simp [mass],mul_zero,sub_zero,add_zero] at he
  linarith

theorem Symplectic.left_zero [Fintype I] [Fintype J] (h : Symplectic a b w)
    (s : Spectrum c z (0 : Coord n) a) (s' : Spectrum c z' r b) :
    ∑ i, w i = (c : ℝ) * Fintype.card I * mass r := by
  have he := h.exponent s s'
  simp only [joint,mixed,Pi.zero_apply,abs_zero,min_eq_left (abs_nonneg (_:ℝ)),sum_const_zero,
    show mass (0 : Coord n) = 0 by simp [mass],mul_zero,zero_sub,add_zero] at he
  linarith

/-- The Schrödinger normal form, with the full symplectic spectrum instead of a sum. -/
def Realization (A : K → Model l →ₗ[ℝ] Model l) (u v : Model l)
    (a : I → ℝ) (b : J → ℝ) (ω : ℂ) : Prop :=
  ∃ (w : Coord l) (ζ : ℂ) (k k' : K), Nonempty (Symplectic a b w) ∧ ‖ζ‖ = 1 ∧
    ω = ∫ x, schrodinger w ζ (A k u) (A k' v) x

variable [Fintype I] [Fintype J] {A : K → Model l →ₗ[ℝ] Model l} {u v : Model l} {ω : ℂ}

theorem Realization.toModel (h : Realization A u v a b ω)
    (s : Spectrum c z t a) (s' : Spectrum c z' r b) :
    2*l = Fintype.card I * Fintype.card J ∧
    InModel A u v c (Fintype.card I) (Fintype.card J) t r ω := by
  obtain ⟨w,ζ,k,k',⟨hw⟩,hζ,hω⟩ := h
  exact ⟨hw.dim,w,ζ,k,k',hw.weightSum_dim s s',hζ,hω⟩

/-- For Hom weights the second defining factor contributes reciprocal eigenvalues. -/
theorem Realization.homModel (h : Realization A u v a (fun j ↦ (b j)⁻¹) ω) {k : Kind}
    (s : Spectrum (copies k) z t a) (s' : Spectrum (copies k.dual) z' r b) :
    2*l = Fintype.card I * Fintype.card J ∧
    InModel A u v k.mult (Fintype.card I) (Fintype.card J) t r ω := by
  rw [copies_dual] at s'
  rw [← copies_eq]
  exact h.toModel s s'.dual

theorem bound [TopologicalSpace K] [CompactSpace K] (A : K → Model l →ₗ[ℝ] Model l)
    (hc : Continuous fun p : Model l × K ↦ A p.2 p.1) :
    ∃ P Q : Seminorm ℝ (Model l), Continuous P ∧ Continuous Q ∧
      ∀ {t : Coord n} {r : Coord m} {a : I → ℝ} {b : J → ℝ} {c z z' : ℕ}
        (_ : Spectrum c z t a) (_ : Spectrum c z' r b) (u v : Model l) (ω : ℂ),
      Realization A u v a b ω → ‖ω‖ ≤
        exp (joint ((c : ℝ) / 2) ((c : ℝ)^2) (Fintype.card I) (Fintype.card J) t r) *
          P u * Q v := by
  obtain ⟨P,Q,hp,hq,hb⟩ := oscillator_bound (n := n) (m := m) A hc
  refine ⟨P,Q,hp,hq,?_⟩
  intro t r a b c z z' s s' u v ω h
  obtain ⟨w,ζ,k,k',hw,hζ,hω⟩ := (h.toModel s s').2
  rw [hω]
  exact hb t r w hw ζ hζ k k' u v

end BMSZ.Analysis.Weights
