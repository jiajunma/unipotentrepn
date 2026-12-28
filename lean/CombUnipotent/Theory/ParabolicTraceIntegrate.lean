import CombUnipotent.Theory.ParabolicTraceNormalize

/-! # Both compact-test integral formulas from algebraic factorization -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  [TopologicalSpace M]
  [MeasurableSpace M]
  [TopologicalSpace G]
  [MeasurableSpace G]
  {p : Parabolic M G}

namespace Factors
variable (d : Factors p)
variable [IsTopologicalGroup M] [BorelSpace M]
  [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G]

theorem split_integral (μ : Measure M) [μ.IsHaarMeasure]
    (f : d.P → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ a, f a ∂(μ.prod d.dn).map d.pair) =
      ∫ m, ∫ n : p.N, f ⟨_,d.inside m n⟩ ∂d.dn ∂μ := by
  let : LocallyCompactSpace p.N := d.radical.locallyCompactSpace
  let : SecondCountableTopology p.N := inferInstanceAs (SecondCountableTopology (p.N : Set G))
  have ht : HasCompactSupport (f ∘ d.pair) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (d.homeo.isProperMap.isCompact_preimage hs.isCompact)
    exact fun _ hx ↦ subset_tsupport f hx
  rw [integral_map d.continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ ((hf.comp d.continuous).integrable_of_hasCompactSupport ht)

theorem decompose {μ : Measure M} [μ.IsHaarMeasure] (e : d.staged μ = d.dg)
    (f : G → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ g, f g ∂d.dg) =
      ∫ k, ∫ a : d.P, f (a.val * k.val) ∂(μ.prod d.dn).map d.pair ∂d.dk := by
  let _ := d.compact
  let : SecondCountableTopology p.K := inferInstanceAs (SecondCountableTopology (p.K : Set G))
  let : LocallyCompactSpace d.P := d.closed.locallyCompactSpace
  let : SecondCountableTopology d.P := inferInstanceAs (SecondCountableTopology (d.P : Set G))
  have := d.parabolic_haar μ
  have hm := (proper_factor (P := d.P) (i := p.K.subtype) d.closed
    continuous_subtypeVal).continuous.measurable
  have hi : Integrable f (d.staged μ) := by
    rw [e]
    exact hf.integrable_of_hasCompactSupport hs
  rw [← e,staged,integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod_symm _ (hi.comp_measurable hm)

end Factors

end BMSZ.Theory.CharacterSpace.Parabolic
