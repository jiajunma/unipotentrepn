import CombUnipotent.Analysis.NativeRallisDilationJets

/-! # Iteration of the first derivative estimate on the compact picture -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  {S : Subgroup K} {χ : S → ℂ} {D : Finset (ℝ → K)}
  {c : ℝ} {Q : ℕ → C(K,ℂ) → C(K,ℂ)}

/-- The first two sup norm bounds suffice for the iteration when the
operators commute with right differentiation. -/
structure Step (χ : S → ℂ) (D : Finset (ℝ → K)) (Q : ℕ → C(K,ℂ) → C(K,ℂ))
    (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  stable : ∀ n f, Covariant χ f → Covariant χ (Q n f)
  sup : ∀ n f, Covariant χ f → ‖Q n f‖ ≤ c * ‖f‖
  first : ∀ n {f a}, Bound χ D 1 f a → ‖Q n f‖ ≤ (1/2:ℝ)^n * (c*a)
  commute : ∀ n d, d ∈ D → ∀ f g, Derivative d f g → Derivative d (Q n f) (Q n g)

theorem Step.estimates (h : Step χ D Q c) : Estimates Q (Bound χ D) c := by
  refine ⟨h.nonneg,fun h ↦ h.zero.2,?_,?_⟩
  · intro m f a n ha
    have h0 (f) (b : Covariant χ f ∧ ‖f‖ ≤ a) :
        Covariant χ (Q n f) ∧ ‖Q n f‖ ≤ c*a :=
      ⟨h.stable n f b.1,(h.sup n f b.1).trans (mul_le_mul_of_nonneg_left b.2 h.nonneg)⟩
    induction m generalizing f with
    | zero => exact h0 f ha.zero
    | succ m ih =>
      refine ⟨h0 f ha.zero,fun d hd ↦ ?_⟩
      obtain ⟨g,hg,he⟩ := ha.2 d hd
      exact ⟨Q n g,ih hg,h.commute n d hd _ _ he⟩
  intro m f a n ha
  induction m generalizing f with
  | zero => exact ⟨h.stable n f ha.zero.1,h.first n ha⟩
  | succ m ih =>
    refine ⟨⟨h.stable n f ha.zero.1,h.first n ha.one⟩,fun d hd ↦ ?_⟩
    obtain ⟨g,hg,he⟩ := ha.2 d hd
    exact ⟨Q n g,ih hg,h.commute n d hd _ _ he⟩

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [PolynormableSpace ℂ X] [CompleteSpace X]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [T2Space W]
  {L : X →L[ℂ] W} {j : C(K,ℂ) →L[ℂ] W} {b : ℕ → C(K,ℂ) → X}

theorem Step.onto (h : Step χ D Q c) (hD : ∀ d ∈ D, Direction d) (hb : Lifts L j Q b)
    (f : C(K,ℂ)) (hf : f ∈ Extension.smooth {e | Direction e}) (he : Covariant χ f) :
    ∃ u, L u = j f :=
  lift h.estimates (fun m ↦ initial hD (hf m) he) hb

end BMSZ.Analysis.StarExact.Dilation
