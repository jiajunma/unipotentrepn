import CombUnipotent.Analysis.OpenCellCompactCharacterRestriction

/-! # Both normalized restrictions from the single Levi character -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Diagonal
variable {I : Type*}


namespace Forms
variable (W : Forms Y T I) (M : Hyperbolic.Space W.b)
  (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y)
  (hd : ∀ x y, W.d x y = M.form x y)
  (hs : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [IsTopologicalGroup K] [SecondCountableTopology K] [T2Space K] [CompactSpace K]
  {i : K →* J} (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  [dk.IsMulLeftInvariant] [dk.IsMulRightInvariant]
  [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J] [MeasurableSpace J] [BorelSpace J]
  [SecondCountableTopology J] [LocallyCompactSpace J]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [WeaklyLocallyCompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
  (dp : Measure P) [dp.IsHaarMeasure] (dj : Measure J) [dj.IsHaarMeasure] [dj.IsMulRightInvariant]
  (ds : Measure S) [ds.IsHaarMeasure] (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
  (R : Diagonal Y P T a b) (hI : W.Image i b) (ht : Continuous T)
  (hk : IsCompact {x | T x = 1}) (hi : Continuous i) (hc : Components i T)
  (C : Stabilizers Y i₁ j₁) (hker : ∀ g, (∀ u, A g u = u) → ∃ s, m g = η s)
  (hb : Continuous b) (hη : Continuous η) (hf : IsCompact (η.ker : Set S))
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (E : (W.planeDatum M hj).Paper V)
variable (ψ : P →* ℂ) (χ₀ : S →* ℂ)
    (hR₀ : ∀ s, η s ∈ Q.R → ψ (smallLift R s) = χ₀ s)
    (hN₀ : ∀ n ∈ Q.N, ∃ s, η s = n ∧ ψ (smallLift R s) = 1 ∧ χ₀ s = 1)


/-- The usual normalized scalar on the small group in (7.16). -/
def targetScalar (χ₀ : S → ℂ) (s : S) : ℂ :=
  (↑(Real.sqrt (Measure.modularCharacter s : ℝ)) : ℂ) * χ₀ s

include hR hd hs dk dp dj ds dh R hI ht hk hi hc C hker hb hη hf E hR₀ hN₀ in
theorem small_pair (s : S) :
    W.induce M hj R ψ (smallLift R s) = targetScalar χ₀ s ∧
    W.induce M hj R (reciprocal ψ) (smallLift R s) = targetScalar (fun x ↦ (χ₀ x)⁻¹) s := by
  have hm := W.small_modular M hR hj hd hs dk dp dj ds dh R hI ht hk hi hc C hker hb hη hf E s
  have he := small_law R ψ χ₀ hR₀ hN₀ s
  rw [W.induce_apply M hj R E,W.induce_apply M hj R E,reciprocal_apply,he,
    targetScalar,targetScalar,hm]
  exact ⟨rfl,rfl⟩

include hR hd hs dk dp dj ds dh R hI ht hk hi hc C hker hb hη hf E hR₀ hN₀ in
theorem target_powers {ν : ℝ} (hν : W.HasExponent M hj R E ψ ν) (s : S) :
    ‖targetScalar χ₀ s‖ = |(Gram.restriction Y.l (B (η s))).det| ^
      ((W.planeDatum M hj).exponent / 2 + ν/2) ∧
    ‖targetScalar (fun x ↦ (χ₀ x)⁻¹) s‖ = |(Gram.restriction Y.l (B (η s))).det| ^
      ((W.planeDatum M hj).exponent / 2 + -ν/2) := by
  obtain ⟨h₁,h₂⟩ :=
    W.small_pair M hR hj hd hs dk dp dj ds dh R hI ht hk hi hc C hker hb hη hf E ψ χ₀ hR₀ hN₀ s
  rw [← h₁,← h₂]
  exact ⟨hν.small W M hj R s,(hν.reciprocal W M hj R).small W M hj R s⟩

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
