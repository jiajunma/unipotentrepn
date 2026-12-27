import CombUnipotent.Analysis.SphericalRootsExtension

/-! # Positivity data, HLS and weak containment on compact covers -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
  {V₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [FiniteDimensional ℂ V₀]
  {C : ClassicalSpace V₀} {M : C.MatrixModel H} {a s : Signature} {μ : ℝ}

namespace Native
open Polar.Lie

namespace Extension
variable [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  (D : Extension G M a) (L : Control a s μ)

def data (dg : Measure G) [dg.IsHaarMeasure] : Data dg a.kind a.rank a.dim s.dim μ where
  rank := a.rank_bound
  size := (ActualMargins.parity_extra s a L.dual).mp L.size
  over := L.over
  Ξ := D.profile
  U := L.U
  J := a.restricted (D.haar dg).region (D.haar dg).b
  T := (D.haar dg).cartan
  Y := a.restrictedDensity (D.haar dg).subset (D.haar dg).pos
  H := D.hc
  bounded := (isBounded_iff (Data.mult_pos _).le D.hc).mpr L.growth
  measurable := by
    have := D.compact
    change Measurable (fun g ↦ (D.profile (D.coord g):ℂ))
    simp only [D.identify]
    exact (Complex.continuous_ofReal.comp D.formula.cont).measurable

theorem coefficient (g : G) :
    (D.data L dg).Ξ ((D.data L dg).T.coord g) = D.spherical g :=
  D.identify g

theorem xi : letI := D.compact
    XiFormula (probability D.K) (fun g ↦ (D.data L dg).Ξ ((D.data L dg).T.coord g)) := by
  have := D.compact
  rw [funext (D.coefficient L)]
  exact D.formula

variable [T2Space G] [SecondCountableTopology G]
  {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {π : Action G P} {τ : Action G Q}

theorem hls (hπ : ∀ z, Continuous fun g ↦ π g z) (hτ : ∀ z, Continuous fun g ↦ τ g z) :
    HLS11 dg D.K π τ (D.data L dg).xi (WeakRegular dg τ) := by
  have := D.compact
  have := D.localG
  have := D.inv dg
  exact (D.xi L).hls hπ hτ

omit [SecondCountableTopology G] in
theorem weak (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (S : Submodule ℂ Q) (hd : Dense (S : Set Q))
    (hl : ∀ y : S, (D.data L dg).Last (Positive.coeff τ y y)) :
    WeakRegular dg τ := by
  have := D.localG
  exact ActualExtension.weak_piece L.dual (D.data L dg) (CHH.weak dg hτ)
    ((D.plane dg).weak hτ) S hd hl

theorem gram_positive (hπ : ∀ z, Continuous fun g ↦ π g z)
    (hτ : ∀ z, Continuous fun g ↦ τ g z)
    (S : Submodule ℂ Q) (hd : Dense (S : Set Q))
    (hl : ∀ y : S, (D.data L dg).Last (Positive.coeff τ y y)) {r : ℕ} (u : Fin r → P) (v : Fin r → Q)
    (hf : ∀ i j, (D.data L dg).First (Positive.coeff π (u i) (u j)))
    (hk : ∀ i j, (D.data L dg).Last (Positive.coeff τ (v i) (v j))) :
    Integrable (Positive.gram π τ u v) dg ∧ Nonnegative (∫ g, Positive.gram π τ u v g ∂dg) := by
  have := D.compact
  have := D.localG
  have := D.inv dg
  exact (D.data L dg).hls (D.xi L) hπ hτ (D.weak L hτ S hd hl) u v hf hk

end Extension
end Native
end BMSZ.Analysis.Positive.ClassicalRoots
