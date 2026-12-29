import CombUnipotent.Analysis.NativeRallisDilationMove

/-! # A sufficient condition for lifting every smooth scalar section -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  {S : Subgroup K} {χ : S → ℂ} {D : Finset (ℝ → K)}
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] (dk : Measure K) [IsFiniteMeasure dk]
  [dk.IsInvInvariant] [dk.IsMulRightInvariant]

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [PolynormableSpace ℂ X] [CompleteSpace X]
  [FirstCountableTopology X] [T2Space X] {φ : ℕ → C(K,ℂ)}
  {W : Type*} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [SeparatingDual ℂ W]
  {L : X →L[ℂ] W} {j : C(K,ℂ) →L[ℂ] W} {y : ℕ → K → X}

/-- A lift of each kernel and all its compact translates.
No bound on derivatives of the translates is required. -/
structure Translates (L : X →L[ℂ] W) (j : C(K,ℂ) →L[ℂ] W)
    (φ : ℕ → C(K,ℂ)) (y : ℕ → K → X) : Prop where
  continuous : ∀ n, Continuous (y n)
  values : ∀ n k, L (y n k) = j (move (φ n) k)
  bound : ∀ p : Seminorm ℂ X, Continuous p → ∃ A r : ℝ, 0 ≤ A ∧ 0 ≤ r ∧
    ∀ n k, p (y n k) ≤ A * r^n

theorem Translates.lifts (h : Translates L j φ y) :
    ∃ b, Lifts L j (error dk φ) b := by
  choose b hb using fun n f ↦ lift_move dk (h.continuous n) (h.values n) f
  refine ⟨b,fun n f ↦ ?_,?_⟩
  · rw [error,sub_sub_cancel]
    exact (hb n f).1
  intro p hp
  obtain ⟨A,r,hA,hr,hy⟩ := h.bound p hp
  refine ⟨dk.real Set.univ*A,r,hr,fun n f ↦ ((hb n f).2 p hp).trans ?_⟩
  have hi : Integrable (fun k ↦ ‖f k‖ * p (y n k)) dk :=
    (f.continuous.norm.mul (hp.comp (h.continuous n))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_mono hi (integrable_const (‖f‖*(A*r^n))) ?_).trans ?_
  · intro k
    exact mul_le_mul (f.norm_coe_le_norm _) (hy n k) (apply_nonneg p _) (norm_nonneg _)
  rw [integral_const,smul_eq_mul]
  exact le_of_eq (by ring)

variable {dk} [dk.IsMulLeftInvariant] [T2Space W]
  {u : C(K,ℂ)} {δ : K → ℝ} {C A : ℝ}

theorem lift_sections (h : Moments dk χ φ u δ C) (hc : Continuous δ)
    (hD : ∀ d ∈ D, Direction d) (hA : 0 ≤ A) (hv : Variation χ D u δ A)
    (hy : Translates L j φ y) (f : C(K,ℂ))
    (hf : f ∈ Extension.smooth {e | Direction e}) (he : Covariant χ f) :
    ∃ z, L z = j f := by
  obtain ⟨b,hb⟩ := hy.lifts dk
  exact (h.step hc hD hA hv).onto hD hb f hf he

end BMSZ.Analysis.StarExact.Dilation
