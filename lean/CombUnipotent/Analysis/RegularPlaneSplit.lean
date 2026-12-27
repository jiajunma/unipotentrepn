import CombUnipotent.Analysis.RegularPlaneVolume

/-! # The split orthogonal endpoint in the matrix formulation of weak containment -/

noncomputable section
namespace BMSZ.Analysis.Positive.RegularPlane
open RootDensity MeasureTheory ActualExtension

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}
  {s a : Signature} {C : ℝ} {J : Coord a.rank → ℝ}

/-- Geometric input about the Cartan mass on the acting group.
It is enough that it is a continuous proper symmetric length. -/
structure Geometric {n : ℕ} {J : Coord n → ℝ} (T : Cartan dg J) : Prop where
  cont : Continuous (fun g ↦ mass (T.coord g))
  inv : ∀ g, mass (T.coord g⁻¹) = mass (T.coord g)
  mul : ∀ g x, mass (T.coord (g*x)) ≤ mass (T.coord g) + mass (T.coord x)
  compact : ∀ R : ℝ, IsCompact {g | mass (T.coord g) ≤ R}

def length (e : SplitPlane s a) (T : Cartan dg J) (h : Geometric T)
    (hc : 0 < C) (hu : ∀ t, J t ≤ C) (hl : ∀ t ∈ orthant a, C ≤ J t) : Length dg where
  l g := mass (T.coord g)
  cont := h.cont
  nonneg _ := mass_nonneg _
  osc g x := by
    have h₁ := h.mul g⁻¹ x
    have h₂ := h.mul g (g⁻¹*x)
    rw [h.inv] at h₁
    rw [mul_inv_cancel_left] at h₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  compact := h.compact
  c := C
  pos := hc
  bounds R hp := RegularPlane.bounds T e.rank hc hu
    (fun t ht ↦ hl t (fun i _ ↦ ht i)) hp (isClosed_le h.cont continuous_const).measurableSet

theorem split (e : SplitPlane s a) (T : Cartan dg J) (h : Geometric T)
    (hc : 0 < C) (hu : ∀ t, J t ≤ C) (hl : ∀ t ∈ orthant a, C ≤ J t)
    (hτ : ∀ z, Continuous fun g ↦ τ g z) : WeakRegular dg τ :=
  Length.weak τ (length e T h hc hu hl) hτ

theorem full (e : SplitPlane s a) (T : Cartan dg (a.jacobian C)) (h : Geometric T)
    (hc : 0 < C) (hτ : ∀ z, Continuous fun g ↦ τ g z) : WeakRegular dg τ :=
  split e T h hc (fun t ↦ (e.jacobian t).le) (fun t _ ↦ (e.jacobian t).ge) hτ

theorem restricted (e : SplitPlane s a) {S : Set (Coord a.rank)} (hs : orthant a ⊆ S)
    (T : Cartan dg (a.restricted S C)) (h : Geometric T)
    (hc : 0 < C) (hτ : ∀ z, Continuous fun g ↦ τ g z) : WeakRegular dg τ := by
  refine split e T h hc ?_ ?_ hτ
  · intro t
    by_cases ht : t ∈ S
    · simp [Signature.restricted,ht,e.rootProd]
    · simpa [Signature.restricted,ht] using hc.le
  · intro t ht
    simp [Signature.restricted,hs ht,e.rootProd]

/-- The geometric input and Jacobian identity are used only in the
exceptional case. No separate weak-containment assumption remains. -/
theorem lemma_6_13 {K : Type*} [TopologicalSpace K] [CompactSpace K] {l : ℕ}
    (T : Cartan dg J) (D : Density a.kind.alpha a.kind.beta (a.kind.nu a.dim) J)
    (hn : a.kind.nu a.dim ≤ s.dim) (chh : CHH88 dg τ (WeakRegular dg τ))
    (edge : SplitPlane s a → Geometric T ∧ ∃ C : ℝ, 0 < C ∧
      (∀ t, J t ≤ C) ∧ (∀ t ∈ orthant a, C ≤ J t))
    (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (S : Submodule ℂ Q) (hd : Dense (S : Set Q))
    (A : K → Model l →ₗ[ℝ] Model l) (hc : Continuous fun p : Model l × K ↦ A p.2 p.1)
    (hb : ∀ y : S, ∃ u v : Model l, ∀ g, InModel A u v a.kind.mult a.dim s.dim
      (T.coord g) (0 : Coord 0) (coeff τ y y g)) : WeakRegular dg τ := by
  refine ActualExtension.lemma_6_13 T D hn chh ?_ S hd A hc
    (fun y ↦ (continuous_const.inner (hτ y)).measurable) hb
  intro e
  obtain ⟨h,C,hC,hu,hl⟩ := edge e
  exact split e T h hC hu hl hτ

end BMSZ.Analysis.Positive.RegularPlane
