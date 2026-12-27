import CombUnipotent.Analysis.RadialPolynomial

/-!
# Polynomial witnesses before restriction to a Cartan subspace

The coordinate map need only have image in the chamber. The argument
does not require a group element above every tuple of real numbers.
-/

noncomputable section
namespace BMSZ.Analysis.RadialPolynomial
open MvPolynomial

variable {n : ℕ} {G σ : Type*} {c μ : ℝ} {Ξ : Coord n → ℝ} {T : G → Coord n}

/-- The geometric input for an invariant quadratic polynomial.
Here exp is the exponential on the tangent space in real coordinates. -/
structure Geometry (T : G → Coord n) (σ : Type*) where
  exp : (σ → ℝ) → G
  incl : Coord n →ₗ[ℝ] (σ → ℝ)
  radial : ∀ g, T (exp (incl (T g))) = T g
  square : MvPolynomial σ ℝ
  trace : ∀ z, eval z square = ∑ i, (T (exp z) i)^2

section Trace
variable {ι : Type*} [Fintype σ] [DecidableEq σ]

/-- The entries of a linear matrix-valued function as actual polynomials. -/
def entry (A : (σ → ℝ) →ₗ[ℝ] (ι → ι → ℝ)) (i j : ι) : MvPolynomial σ ℝ :=
  ∑ a : σ, X a * C (A (fun k ↦ if a = k then 1 else 0) i j)

theorem eval_entry (A : (σ → ℝ) →ₗ[ℝ] (ι → ι → ℝ)) (i j : ι) (z : σ → ℝ) :
    eval z (entry A i j) = A z i j := by
  rw [LinearMap.pi_apply_eq_sum_univ A z]
  simp [entry, Finset.sum_apply]

/-- A way to supply the geometric data using only the real trace of the
square. The scalar factor absorbs any realification multiplicity. -/
def Geometry.ofTrace [Fintype ι] (exp : (σ → ℝ) → G) (incl : Coord n →ₗ[ℝ] (σ → ℝ))
    (hr : ∀ g, T (exp (incl (T g))) = T g)
    (A : (σ → ℝ) →ₗ[ℝ] (ι → ι → ℝ)) (r : ℝ) (h : r ≠ 0)
    (ht : ∀ z, ∑ i, ∑ j, A z i j * A z j i = r * ∑ k, (T (exp z) k)^2) :
    Geometry T σ where
  exp := exp
  incl := incl
  radial := hr
  square := C r⁻¹ * ∑ i, ∑ j, entry A i j * entry A j i
  trace z := by
    simp only [map_mul,eval_C,map_sum,eval_entry,ht]
    exact inv_mul_cancel_left₀ h _

end Trace

/-- Constancy on compact double cosets, expressed using their Cartan coordinates. -/
def Radial (T : G → Coord n) (f : G → ℝ) : Prop := ∀ g h, T g = T h → f g = f h

/-- Polynomiality on the full tangent space of the symmetric space. -/
def PolynomialOn (d : Geometry T σ) (f : G → ℝ) : Prop :=
  ∃ P : MvPolynomial σ ℝ, ∀ z, f (d.exp z) = eval z P

variable {d : Geometry T σ} {f : G → ℝ}

theorem PolynomialOn.restrict (h : PolynomialOn d f) (hr : Radial T f) :
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ g, f g = eval (T g) P := by
  obtain ⟨P,hP⟩ := h
  refine ⟨pull d.incl P, fun g ↦ ?_⟩
  rw [eval_pull, ← hP]
  exact hr _ _ (d.radial g).symm

theorem Geometry.invariant_poly (d : Geometry T σ) (A : ℝ) (k : ℕ) :
    PolynomialOn d (fun g ↦ A * invariantPoly k (T g)) := by
  refine ⟨C A * (1 + d.square)^k,fun z ↦ ?_⟩
  simp only [map_mul,eval_C,map_pow,map_add,map_one,d.trace,invariantPoly]

/-- Equivalence on G itself. An arbitrary coefficient majorant F need not
be bi-invariant. Only its polynomial witness has this requirement. -/
theorem definition_6_5 (d : Geometry T σ) (hΞ : ∀ t, 0 ≤ Ξ t) (F : G → ℝ) :
    (∃ f : G → ℝ, Radial T f ∧ PolynomialOn d f ∧ (∀ g, 0 < f g) ∧
      ∀ g, F g ≤ f g * psi c (T g) ^ μ * Ξ (T g)) ↔
    ∃ U : Coord n → ℝ, IsBounded c μ Ξ U ∧ ∀ g, F g ≤ U (T g) := by
  constructor
  · rintro ⟨f,hr,hp,_,hf⟩
    obtain ⟨P,hP⟩ := hp.restrict hr
    obtain ⟨A,k,hA,h⟩ := invariant_bound P
    refine ⟨fun t ↦ A * invariantPoly k t * psi c t ^ μ * Ξ t,
      ⟨A,k,hA,fun _ ↦ le_rfl⟩,fun g ↦ ?_⟩
    refine (hf g).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos (psi_pos _ _) _).le) (hΞ _))
    rw [hP]
    exact (le_abs_self _).trans (h _)
  · rintro ⟨U,⟨A,k,hA,h⟩,hU⟩
    exact ⟨fun g ↦ A * invariantPoly k (T g),
      fun g g' he ↦ congrArg (fun t ↦ A * invariantPoly k t) he, d.invariant_poly A k,
      fun _ ↦ mul_pos hA (invariantPoly_pos _ _),fun g ↦ (hU g).trans (h _)⟩

end BMSZ.Analysis.RadialPolynomial
