import CombUnipotent.Analysis.OpenCellCompactCharacterSmall

/-! # Comparison with the intrinsic modular character of the subgroup -/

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

include ds in
theorem modular_unique (s : S) (r : ℝ≥0)
    (h : ∀ F : S → ℝ≥0∞, Measurable F →
      (∫⁻ t, F (t*s) ∂ds) = (r : ℝ≥0∞) * ∫⁻ t, F t ∂ds) :
    Measure.modularCharacter s = r := by
  obtain ⟨K,hK,hn⟩ := exists_compact_mem_nhds (1:S)
  have hf : Measurable (K.indicator (1 : S → ℝ≥0∞)) := measurable_one.indicator hK.measurableSet
  have he := (ParabolicScale.right_shift ds s hf).symm.trans (h _ hf)
  rw [lintegral_indicator_one hK.measurableSet] at he
  exact ENNReal.coe_injective ((ENNReal.mul_left_inj
    (ds.measure_pos_of_mem_nhds hn).ne' hK.measure_lt_top.ne).mp he)

include R ds dh C hker hb hη hf hc ht hd hs in
omit [dk.IsMulRightInvariant] [IsTopologicalGroup J] [T2Space J] [MeasurableSpace J]
  [BorelSpace J] [SecondCountableTopology J] [LocallyCompactSpace J] in
theorem small_modular_of_model {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [T2Space Ω] {p : J → Ω} {δ : J → ℝ≥0}
    (O : OrbitModel P p i δ dk) (hI : W.Image i b) {d : ℝ}
    (hδ : ∀ t ∈ P, (δ t : ℝ) = |LinearMap.det (planeEnd Y T t)| ^ d) (s : S) :
    Measure.modularCharacter s = δ (b (η s)) := by
  apply modular_unique ds
  intro F hF
  exact (restriction_7_16 O R C hker hb hη hf W
    (W.extends_of_full M hd hs (hI.full R)) ht hc hδ ds dh s F hF).1

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
