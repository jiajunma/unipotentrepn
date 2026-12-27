import CombUnipotent.Analysis.CHH
import CombUnipotent.Analysis.RegularPlaneSplit
import CombUnipotent.Analysis.SphericalVectorPositive

/-! # The weak containment and positivity criteria from geometric inputs -/

noncomputable section
namespace BMSZ.Analysis.Positive
open RootDensity MeasureTheory ActualExtension

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {dg : Measure G} [dg.IsHaarMeasure]
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {τ : Action G Q} {s a : Signature} {J : Coord a.rank → ℝ}

/-- Lemma 6.13 without any assumption about weak containment.
The geometric hypotheses on the split plane are used only when the
oscillator partner has dimension zero. -/
theorem weak_6_13 {K : Type*} [TopologicalSpace K] [CompactSpace K] {l : ℕ}
    (T : Cartan dg J) (D : Density a.kind.alpha a.kind.beta (a.kind.nu a.dim) J)
    (hn : a.kind.nu a.dim ≤ s.dim)
    (edge : SplitPlane s a → RegularPlane.Geometric T ∧ ∃ C : ℝ, 0 < C ∧
      (∀ t, J t ≤ C) ∧ (∀ t ∈ orthant a, C ≤ J t))
    (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (S : Submodule ℂ Q) (hd : Dense (S : Set Q))
    (A : K → Model l →ₗ[ℝ] Model l) (hc : Continuous fun p : Model l × K ↦ A p.2 p.1)
    (hb : ∀ y : S, ∃ u v : Model l, ∀ g, InModel A u v a.kind.mult a.dim s.dim
      (T.coord g) (0 : Coord 0) (coeff τ y y g)) : WeakRegular dg τ :=
  RegularPlane.lemma_6_13 T D hn (CHH.weak dg hτ) edge hτ S hd A hc hb

/-- The only exceptional input to the split oscillator criterion. -/
def PlaneGeometry (a : Signature) (dg : Measure G) : Prop :=
  a.kind = .D → a.p = 1 → a.q = 1 → Nonempty (RegularPlane.Length dg)

omit [LocallyCompactSpace G] [CompleteSpace Q] in
theorem PlaneGeometry.weak (h : PlaneGeometry a dg) (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (hd : a.kind = .D) (hp : a.p = 1) (hq : a.q = 1) : WeakRegular dg τ :=
  RegularPlane.Length.weak τ (h hd hp hq).some hτ

end BMSZ.Analysis.Positive
