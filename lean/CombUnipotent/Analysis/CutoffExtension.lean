import CombUnipotent.Analysis.CutoffKernel

/-!
# Construction Lemma 7.7 on both sides

The input consists of the compact section model, the nullity of the
complement, and growth data. Absolute convergence is deduced before
the two cutoff limits. The final kernel identities also cover the mixed
test and full pairings used immediately after (7.18).
-/

noncomputable section
namespace BMSZ.Analysis.Cutoff

open MeasureTheory Filter Function
open scoped Topology

variable {G K E F : Type*} [MeasurableSpace K] [MeasurableSpace G]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {dg : Measure G} {dk : Measure K} [TopologicalSpace K] {Ω : Set K}

/-- Compact section hypotheses. The nullity assumption concerns the inverse
image of the open cell complement in the compact model. -/
structure Realized (C : CompactModel dk G E F) (u : Exhaustion Ω)
    (X X₀ : Submodule ℂ (K → E)) (Y Y₀ : Submodule ℂ (K → F)) : Prop where
  left : Sections u C.p X X₀
  right : Sections u C.q Y Y₀
  meas : ∀ x ∈ X, ∀ y ∈ Y, Measurable (uncurry (C.kernel x y))
  null : dk Ωᶜ = 0

variable {C : CompactModel dk G E F} {u : Exhaustion Ω}
  {X X₀ : Submodule ℂ (K → E)} {Y Y₀ : Submodule ℂ (K → F)}
  {x : K → E} {y : K → F} {n m : ℕ} {s : Kind} {N M χ μ : ℝ}
  [CompactSpace K] [SFinite dk]
  (D : Radial dg dk s N M χ μ n m C.U C.ρ) (hμ : 2*|χ| - M/2 - s.mult < μ)
  (R : Realized C u X X₀ Y Y₀)

include D hμ R

theorem Realized.majorant (hx : x ∈ X) (hy : y ∈ Y) :
    ∃ φ, Dominates dg dk φ (C.kernel x y) :=
  CompactModel.dominates (D.integrable hμ C.measU C.nonneg C.measρ)
    (R.meas x hx y hy) R.left R.right hx hy

theorem Realized.absolute (hx : x ∈ X) (hy : y ∈ Y) :
    Integrable (uncurry (C.kernel x y)) (dg.prod dk) ∧
    Integrable (fun g ↦ ∫ k, C.kernel x y g k ∂dk) dg := by
  obtain ⟨_,h⟩ := R.majorant D hμ hx hy
  exact ⟨h.integrable_prod,h.integrable_outer⟩

theorem Realized.right_limit (hx : x ∈ X) (hy : y ∈ Y) :
    Tendsto (fun j ↦ C.pair dg x (u.trim j y)) atTop (𝓝 (C.pair dg x y)) := by
  obtain ⟨_,h⟩ := R.majorant D hμ hx hy
  exact h.limit (F := fun j ↦ C.kernel x (u.trim j y)) (a := fun _ ↦ id)
    u R.null (fun _ ↦ QuasiMeasurePreserving.id dk)
    (fun j ↦ R.meas x hx _ (R.right.closed j y hy)) (C.cut_right (u := u))

theorem Realized.left_limit (hx : x ∈ X) (hy : y ∈ Y) :
    Tendsto (fun j ↦ C.pair dg (u.trim j x) y) atTop (𝓝 (C.pair dg x y)) := by
  obtain ⟨_,h⟩ := R.majorant D hμ hx hy
  exact h.limit (F := fun j ↦ C.kernel (u.trim j x) y) (a := fun g ↦ (C.action g).move)
    u R.null (fun g ↦ (C.action g).quasi)
    (fun j ↦ R.meas _ (R.left.closed j x hx) y hy) (C.cut_left (u := u))

/-- Construction Lemma 7.7, equation (7.18). -/
theorem lemma_7_7 (hx : x ∈ X) :
    (∀ y ∈ Y₀, C.pair dg x y = 0) ↔ ∀ y ∈ Y, C.pair dg x y = 0 := by
  refine ⟨fun hz y hy ↦ ?_, fun h y hy ↦ h y (R.right.sub hy)⟩
  have ht := R.right_limit D hμ hx hy
  have hz' (j : ℕ) := hz _ (R.right.test j hy)
  simp only [hz'] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem lemma_7_7_dual (hy : y ∈ Y) :
    (∀ x ∈ X₀, C.pair dg x y = 0) ↔ ∀ x ∈ X, C.pair dg x y = 0 := by
  refine ⟨fun hz x hx ↦ ?_, fun h x hx ↦ h x (R.left.sub hx)⟩
  have ht := R.left_limit D hμ hx hy
  have hz' (j : ℕ) := hz _ (R.left.test j hx)
  simp only [hz'] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem test_kernels :
    {x ∈ X₀ | ∀ y ∈ Y₀, C.pair dg x y = 0} =
      (X₀ : Set (K → E)) ∩ {x ∈ X | ∀ y ∈ Y, C.pair dg x y = 0} ∧
    {y ∈ Y₀ | ∀ x ∈ X₀, C.pair dg x y = 0} =
      (Y₀ : Set (K → F)) ∩ {y ∈ Y | ∀ x ∈ X, C.pair dg x y = 0} := by
  constructor
  · ext x
    exact ⟨fun h ↦ ⟨h.1, R.left.sub h.1,
      (lemma_7_7 D hμ R (R.left.sub h.1)).mp h.2⟩, fun h ↦ ⟨h.1,
      (lemma_7_7 D hμ R h.2.1).mpr h.2.2⟩⟩
  · ext y
    exact ⟨fun h ↦ ⟨h.1, R.right.sub h.1,
      (lemma_7_7_dual D hμ R (R.right.sub h.1)).mp h.2⟩, fun h ↦ ⟨h.1,
      (lemma_7_7_dual D hμ R h.2.1).mpr h.2.2⟩⟩

end BMSZ.Analysis.Cutoff
