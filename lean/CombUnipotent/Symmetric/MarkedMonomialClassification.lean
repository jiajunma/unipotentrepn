import CombUnipotent.Symmetric.MarkedMonomialCoordinates

/-! # Complex coordinate periods recover all integral exponents -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open scoped Real

variable {n : ℕ}

/-- Complex differentiability at the identity on each coordinate exponential
is sufficient. In particular there is no prior integrality hypothesis. -/
def RegularAxes (χ : (Fin n → ℂˣ) →* ℂ) : Prop :=
  ∀ i : Fin n, DifferentiableAt ℂ (fun t : ℂ ↦ χ (coordRay i t)) 0

theorem coordRay_unit (i : Fin n) {t : ℂ} (ht : Complex.exp t = 1) :
    coordRay i t = 1 := by
  have he : diagUnit t = 1 := Units.ext ht
  rw [coordRay, he, Pi.mulSingle_one]

theorem coordRay_period (i : Fin n) : coordRay i (2 * π * Complex.I) = 1 :=
  coordRay_unit i (Complex.exp_eq_one_iff.mpr ⟨1, by simp⟩)

theorem integral_on_axis {χ : (Fin n → ℂˣ) →* ℂ} (h : RegularAxes χ) (i : Fin n) :
    ∃ k : ℤ, ∀ t : ℂ, χ (coordRay i t) = Complex.exp (t * (k : ℂ)) := by
  let f : ℂ → ℂ := fun t ↦ χ (coordRay i t)
  have hm (z w : ℂ) : f (z + w) = f z * f w := by
    simp only [f, coordRay_add, map_mul]
  have h₀ : f 0 = 1 := by rw [show f 0 = χ (coordRay i 0) from rfl,
    coordRay_unit i Complex.exp_zero, map_one]
  have hd : HasDerivAt f (deriv f 0) 0 := (h i).hasDerivAt
  have he := complex_exp_of_deriv f _ h₀ (complex_additive_deriv f _ hm hd)
  have hp : Complex.exp ((2 * π * Complex.I) * deriv f 0) = 1 := by
    rw [← he]
    exact (congrArg χ (coordRay_period i)).trans (map_one χ)
  obtain ⟨k, hk⟩ := integral_of_period _ hp
  exact ⟨k, fun t ↦ by rw [← hk]; exact he t⟩

theorem monomial_axes_deriv (w : Fin n → ℤ) (i : Fin n) :
    HasDerivAt (fun t : ℂ ↦ monomial w (coordRay i t)) (w i : ℂ) 0 := by
  simp_rw [monomial_axis]
  exact complex_exp_deriv _

theorem monomial_regular (w : Fin n → ℤ) : RegularAxes (monomial w) :=
  fun i ↦ (monomial_axes_deriv w i).differentiableAt

theorem monomial_injective : Function.Injective (monomial (n := n)) := by
  intro w v he
  funext i
  have ha := monomial_axes_deriv w i
  rw [he] at ha
  exact Int.cast_injective (α := ℂ) (ha.unique (monomial_axes_deriv v i))

theorem monomial_unique (χ : (Fin n → ℂˣ) →* ℂ) :
    RegularAxes χ ↔ ∃! w : Fin n → ℤ, χ = monomial w := by
  constructor
  · intro h
    choose w hw using integral_on_axis h
    have he : χ = monomial w := by
      apply MonoidHom.ext
      intro z
      rw [character_axes χ, character_axes (monomial w)]
      exact Finset.prod_congr rfl fun i _ ↦ (hw i _).trans (monomial_axis w i _).symm
    exact ⟨w, he, fun _ hv ↦ monomial_injective (hv.symm.trans he)⟩
  · rintro ⟨w, rfl, _⟩
    exact monomial_regular w

end BMSZ.Counting.Symmetric.Marked.Cartan
