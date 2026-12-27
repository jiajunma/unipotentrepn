import CombUnipotent.Analysis.VacuumWeights
import CombUnipotent.Analysis.QuaternionicBoundaryHaar

/-! # From Cartan normal form to the two-group obstruction in (7.8) -/

noncomputable section
namespace BMSZ.Analysis.Vacuum
open Weights RankOne Real MeasureTheory

variable {l n m c z z' : ℕ} {t : Coord n} {r : Coord m}

/-- Normal form for a vacuum coefficient. The defining spectra, the
matching of the Hom weights, and the compact characters are the model
inputs. The value of the integral is not prescribed. -/
def CartanValue (c z z' : ℕ) (t : Coord n) (r : Coord m) (ζ value : ℂ) : Prop :=
  ∃ (a : Fin (2*c*n + z) → ℝ) (b : Fin (2*c*m + z') → ℝ)
    (l : ℕ) (w : Coord l) (α β γ : ℂ),
    Nonempty (Spectrum c z t a) ∧ Nonempty (Spectrum c z' r b) ∧
    Nonempty (Symplectic a (fun j ↦ (b j)⁻¹) w) ∧
    ζ = α * β * star γ ∧
    value = ∫ x, schrodinger w α (β • vector l) (γ • vector l) x

theorem phase_integral (w : Coord l) (α β γ : ℂ) :
    (∫ x, schrodinger w α (β • vector l) (γ • vector l) x) =
      ∫ x, schrodinger w (α * β * star γ) (vector l) (vector l) x := by
  congr 1
  funext x
  simp only [schrodinger, smul_apply, smul_eq_mul, star_mul]
  ring

theorem CartanValue.eval {ζ v : ℂ} (h : CartanValue c z z' t r ζ v) :
    v = ζ * (coefficient c z z' t r : ℂ) := by
  obtain ⟨a, b, l, w, α, β, γ, ⟨s⟩, ⟨s'⟩, ⟨hs⟩, rfl, rfl⟩ := h
  rw [phase_integral, gaussian_spectrum hs s s'.dual]

theorem CartanValue.abs {ζ v : ℂ} (h : CartanValue c z z' t r ζ v) (hz : ‖ζ‖ = 1) :
    ‖v‖ = coefficient c z z' t r := by
  rw [h.eval, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg (coefficient_pos ..).le]

theorem CartanValue.rank_one {ζ v : ℂ} {t r : Coord 1} (h : CartanValue c 0 0 t r ζ v) :
    v = ζ * (kernel (t 0) (r 0) ^ (c*c) : ℝ) := by
  rw [h.eval, Vacuum.rank_one]

theorem CartanValue.rank_one_abs {ζ v : ℂ} {t r : Coord 1}
    (h : CartanValue c 0 0 t r ζ v) (hz : ‖ζ‖ = 1) :
    ‖v‖ = kernel (t 0) (r 0) ^ (c*c) := by
  rw [h.abs hz, Vacuum.rank_one]

open QuaternionicBoundary

/-- In both orders the compact determinant in §4.3 is raised to
half the signature difference of the balanced quaternionic member. -/
theorem balanced_character (d : ℂ) (p : ℤ) : d ^ ((p - p) / 2) = 1 := by simp

variable {G G' : Type*} [MeasurableSpace G] [MeasurableSpace G']
  {dg : Measure G} {dg' : Measure G'} [SFinite dg] [SFinite dg'] {C B : ℝ}
  (T : Cartan (n := 1) dg (middle.jacobian C))
  (U : Cartan (n := 1) dg' (outside.jacobian B))

/-- The printed conditions do not ensure absolute convergence of (7.8)
in this model, independently of the two phase functions. -/
theorem double_diverges (hC : 0 < C) (hB : 0 < B)
    (hT : Measurable T.coord) (hU : Measurable U.coord)
    {f : G → G' → ℂ} {h : G → ℂ}
    (hf : ∀ g y, ∃ ζ, ‖ζ‖ = 1 ∧ CartanValue 2 0 0 (T.coord g) (U.coord y) ζ (f g y))
    (hh : ∀ g, ∃ ζ, ‖ζ‖ = 1 ∧ CartanValue 2 0 0 (T.coord g) (0 : Coord 1) ζ (h g)) :
    ¬ Integrable (fun p : G × G' ↦ f p.1 p.2 * h p.1) (dg.prod dg') := by
  refine haar_diverges T U hC hB hT hU _ ?_
  intro g y
  obtain ⟨_, hζ, h₁⟩ := hf g y
  obtain ⟨_, hη, h₂⟩ := hh g
  rw [norm_mul, h₁.rank_one_abs hζ, h₂.rank_one_abs hη]
  rfl

end BMSZ.Analysis.Vacuum
