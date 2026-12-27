import CombUnipotent.Analysis.RegularPlaneCoordinatesOrthogonal

/-! # Weak containment and the failure of the diagonal test at the same endpoint -/

noncomputable section
namespace BMSZ.Analysis.Positive.RegularPlane
open MeasureTheory RootDensity ActualExtension
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}

include dg
omit [T2Space G] in
theorem Axis.infinite (A : Axis G) : dg Set.univ = ∞ := by
  obtain ⟨c,hc,h⟩ := A.volume dg
  by_contra hn
  let R := (dg.real Set.univ + 1)/(2*c)
  have hr : 0 < R := by unfold R; positivity
  have hu := measureReal_mono (μ := dg) (Set.subset_univ {x | |A.t x| ≤ R}) hn
  rw [h R hr,show 2*c*R = dg.real Set.univ + 1 from mul_div_cancel₀ _ (by positivity)] at hu
  linarith

theorem Axis.line (A : Axis G) (hτ : ∀ v, Continuous fun g ↦ τ g v)
    (hQ : Module.finrank ℂ Q = 1) :
    WeakRegular dg τ ∧ ∀ (S : Submodule ℂ Q), Dense (S : Set Q) → ∀ p : ℝ,
      ¬ ∀ y : S, Integrable (fun g ↦ ‖coeff τ y y g‖ ^ p) dg := by
  have : Nontrivial Q := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℂ Q by omega)
  exact ⟨A.weak dg hτ,fun S hd p ↦ no_dense_powers (A.infinite dg) (scalar_norm hQ τ) S hd p⟩

variable {s a : Signature} {J : Coord a.rank → ℝ}

/-- In the exceptional branch only the original split group, or a cover
admitting an axis, is needed. No Cartan-coordinate identification or
prescribed density normalization is used in that branch. -/
theorem axial_lemma_6_13 {K : Type*} [TopologicalSpace K] [CompactSpace K] {l : ℕ}
    (T : Cartan dg J) (D : Density a.kind.alpha a.kind.beta (a.kind.nu a.dim) J)
    (hn : a.kind.nu a.dim ≤ s.dim) (chh : CHH88 dg τ (WeakRegular dg τ))
    (edge : SplitPlane s a → Nonempty (Axis G))
    (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (S : Submodule ℂ Q) (hd : Dense (S : Set Q))
    (A : K → Model l →ₗ[ℝ] Model l) (hc : Continuous fun p : Model l × K ↦ A p.2 p.1)
    (hb : ∀ y : S, ∃ u v : Model l, ∀ g, InModel A u v a.kind.mult a.dim s.dim
      (T.coord g) (0 : Coord 0) (coeff τ y y g)) : WeakRegular dg τ := by
  refine ActualExtension.lemma_6_13 T D hn chh ?_ S hd A hc
    (fun y ↦ (continuous_const.inner (hτ y)).measurable) hb
  intro h
  obtain ⟨X⟩ := edge h
  exact X.weak dg hτ

end BMSZ.Analysis.Positive.RegularPlane
