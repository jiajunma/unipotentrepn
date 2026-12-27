import CombUnipotent.Analysis.WeakSmoothData

/-!
# The split oscillator is bounded directly by the spherical function

The lower Harish-Chandra estimate, the nonnegativity of the indexed
moment, and the cut inequality suffice. Only the spherical function
needs to be bi-invariant. No invariance of the Cartan selector is used.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

section
variable {G : Type*} [MeasurableSpace G] {dg : Measure G}
  {s : Kind} {n d N : ℕ} {μ : ℝ} (D : Data dg s n d N μ)

theorem Data.last_xi {a : G → ℂ} (ha : D.Last a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖a g‖ ≤ C * D.Ξ (D.T.coord g) := by
  obtain ⟨_,A,hA,h⟩ := ha
  refine ⟨A * D.H.C,mul_nonneg hA D.H.hC.le,fun g ↦ ?_⟩
  rw [mul_assoc]
  refine (h g).trans (mul_le_mul_of_nonneg_left (le_trans ?_ (D.H.lower _)) hA)
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cut_ge s d) (half_pos (Data.mult_pos s)).le)
    (mass_nonneg (D.T.coord g))
  have h₂ := mul_nonneg s.beta_pos.le (moment_nonneg (D.T.coord g))
  unfold rho
  linarith

end

section
variable {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
  [MeasurableSpace K] {dk : Measure K} {Ξ : G → ℝ}

theorem XiFormula.double_coset (X : XiFormula dk Ξ) (g : G) (k l : K) :
    Ξ ((k : G)⁻¹ * g * l) = Ξ g := by
  calc
    _ = Ξ (g * l) := by rw [mul_assoc]; exact X.left k⁻¹ _
    _ = Ξ ((g * l)⁻¹) := (X.inv _).symm
    _ = Ξ (g⁻¹) := by rw [mul_inv_rev]; exact X.left l⁻¹ _
    _ = Ξ g := X.inv _

end

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {dk : Measure K} [IsProbabilityMeasure dk] {Ξ : G → ℝ}
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}
  {r : ℕ}
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [CompleteSpace P] [dg.IsInvInvariant] {π : Action G P}

theorem XiFormula.hls_bounded [dk.IsOpenPosMeasure] (X : XiFormula dk Ξ)
    (hπ : ∀ z, Continuous fun g ↦ π g z)
    (hτ : ∀ z, Continuous fun g ↦ τ g z) (hw : WeakRegular dg τ)
    (u : Fin r → P) (v : Fin r → Q)
    (hi : ∀ i j, Integrable (fun g ↦ coeff π (u i) (u j) g * (Ξ g : ℂ)) dg)
    (hb : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖coeff τ (v i) (v j) g‖ ≤ C * Ξ g) :
    Integrable (gram π τ u v) dg ∧ Nonnegative (∫ g, gram π τ u v g ∂dg) := by
  refine X.hls_unaveraged hπ hτ hw u v hi ?_
  intro i j
  obtain ⟨C,_,hc⟩ := hb i j
  refine ⟨_,(hi i j).norm.const_mul C,fun g k l ↦ ?_⟩
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (X.pos g).le]
  refine (mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)).trans_eq ?_
  rw [X.double_coset]
  ring

theorem Data.hls [dk.IsOpenPosMeasure] {s : Kind} {n d N : ℕ} {μ : ℝ}
    (D : Data dg s n d N μ) (X : XiFormula dk (fun g ↦ D.Ξ (D.T.coord g)))
    (hπ : ∀ z, Continuous fun g ↦ π g z)
    (hτ : ∀ z, Continuous fun g ↦ τ g z) (hw : WeakRegular dg τ)
    (u : Fin r → P) (v : Fin r → Q)
    (hf : ∀ i j, D.First (coeff π (u i) (u j)))
    (hk : ∀ i j, D.Last (coeff τ (v i) (v j))) :
    Integrable (gram π τ u v) dg ∧ Nonnegative (∫ g, gram π τ u v g ∂dg) :=
  X.hls_bounded hπ hτ hw u v (fun i j ↦ D.weighted (hf i j))
    (fun i j ↦ D.last_xi (hk i j))

end BMSZ.Analysis.Positive
