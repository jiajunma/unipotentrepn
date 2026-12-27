import CombUnipotent.Analysis.OpenCellCompactCharacterSmallMod

/-! # Equation (7.16) as a modular character identity -/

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

include hR hd hs dk dp dj ds dh R hI ht hk hi hc C hker hb hη hf E in
theorem small_modular (s : S) :
    (Measure.modularCharacter s : ℝ) = W.modulus M hj R (smallLift R s) := by
  have : T2Space (J ⧸ P) := Iwasawa.hausdorff (R.closed ht)
  let : MeasurableSpace (J ⧸ P) := borel _
  have : BorelSpace (J ⧸ P) := ⟨rfl⟩
  have hdec := W.iwasawa M hR hj hd hs R hI.compactFull
  let c := W.deltaHalf M hj R
  have hcont : Continuous c := by
    simpa [induce] using W.induce_continuous M hj R (ψ := 1) ht continuous_one
  have hn (t : P) : ‖c t‖ =
      |(planeEnd Y T t).det| ^ ((W.planeDatum M hj).exponent / 2) :=
    Complex.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  have hr (t : P) : c t * c t = (‖c t * c t‖ : ℂ) := by
    rw [norm_mul,hn,Complex.ofReal_mul]
    rfl
  obtain ⟨δ,hδ,_,hpow⟩ := R.canonical ht hi hdec hcont hcont hn hn hr
  have hp (t : P) : (δ t : ℝ) = W.modulus M hj R t := by
    rw [hpow _ t.prop,add_halves,W.modulus_eq M hj R E.central]
  have hmod : Iwasawa.Modulus δ dp := by
    intro t F hF
    rw [W.right_translate M hR hj hd hs R hI (W.proper_ambient M hj hd hI ht hk) dp t F hF,
      ← hp,ENNReal.ofReal_coe_nnreal]
  have : LocallyCompactSpace P := (R.closed ht).locallyCompactSpace
  have : SecondCountableTopology P := inferInstanceAs (SecondCountableTopology (P : Set J))
  have ho := hδ.model hmod dk dj
  rw [W.small_modular_of_model M hd hs dk ds dh R ht hc C hker hb hη hf ho hI hpow s]
  exact hp (smallLift R s)

end Forms
end Diagonal
end Compact
end BMSZ.Analysis.OpenCell
