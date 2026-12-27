import CombUnipotent.Analysis.SphericalRootsOppositeModular

/-! # Compact upper level sets before any full-measure hypothesis -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory MeasureTheory.Measure Topology Bruhat

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {B K M L : Subgroup G} [LocallyCompactSpace B] [CompactSpace K]
  (D : ANCoordinates B K)

def density (l : L) : ℝ := D.weight (l : G)⁻¹ ^ 2

omit [T2Space G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem compact_lower (U : Set L) (hu : IsCompact U) (hn : U.Nonempty)
    (hc : Continuous D.weight) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ U, ∀ l : L, density D l * c ≤ density D (u*l) := by
  let f (y : K × L) := D.weight ((y.1 : G)*(y.2 : G)⁻¹)^2
  have hf : Continuous f := (hc.comp ((continuous_subtypeVal.comp continuous_fst).mul
    (continuous_subtypeVal.comp continuous_snd).inv)).pow 2
  obtain ⟨p,_,hp⟩ := ((isCompact_univ (X := K)).prod hu).exists_isMinOn
    (Set.univ_nonempty.prod hn) hf.continuousOn
  refine ⟨f p,?_,fun u hu l ↦ ?_⟩
  · unfold f
    exact pow_pos (D.weight_pos _) _
  have hh : f p ≤ f (D.κ (l : G)⁻¹, u) := hp ⟨Set.mem_univ _,hu⟩
  rw [density,density,Subgroup.coe_mul,mul_inv_rev,D.weight_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

omit [SecondCountableTopology G] in
theorem compact_level [LocallyCompactSpace L] (dl : Measure L) [dl.IsHaarMeasure]
    [dl.IsMulRightInvariant] [dl.InnerRegularCompactLTTop]
    (hc : Continuous D.weight) (hi : Integrable (density D) dl)
    {ε : ℝ} (he : 0 < ε) : IsCompact {l : L | ε ≤ density D l} := by
  obtain ⟨U,hu,hn⟩ := exists_compact_mem_nhds (1 : L)
  obtain ⟨c,hc',h⟩ := compact_lower D U hu (Set.nonempty_of_mem (mem_of_mem_nhds hn)) hc
  have ht : Continuous (density D (L := L)) :=
    (hc.comp continuous_subtypeVal.inv).pow 2
  let A := {l : L | ε*c ≤ density D l}
  have ha : IsClosed A := isClosed_le continuous_const ht
  have hf : dl A < ⊤ := hi.measure_ge_lt_top (mul_pos he hc')
  obtain ⟨V,_,hv,hm⟩ := ha.measurableSet.exists_isCompact_sdiff_lt hf.ne
    (measure_pos_of_mem_nhds dl hn).ne'
  refine IsCompact.of_isClosed_subset ((hu.prod hv).image
    (show Continuous fun p : L × L ↦ p.1⁻¹ * p.2 by fun_prop))
    (isClosed_le continuous_const ht) ?_
  intro l hl
  obtain ⟨u,hu',hv'⟩ : ∃ u ∈ U, u*l ∈ V := by
    by_contra! hh
    have hs : U ⊆ (· * l) ⁻¹' (A \ V) := by
      intro u hu'
      exact ⟨(mul_le_mul_of_nonneg_right hl hc'.le).trans (h u hu' l),hh _ hu'⟩
    have hl' := measure_mono (μ := dl) hs
    rw [measure_preimage_mul_right] at hl'
    exact hm.not_ge hl'
  exact ⟨(u,u*l),⟨hu',hv'⟩,inv_mul_cancel_left u l⟩

variable {R : Signature} {n : ℕ} {o : Order R n}
    {C : Triangular.Chart B (w o)} {D} {O : Opposite C K M L}

theorem Expression.integral (E : Expression D O) (dm : Measure M)
    [dm.IsHaarMeasure] [IsProbabilityMeasure dm] :
    Integrable (density D) (O.dl dm) := by
  obtain ⟨c,_,h⟩ := mellin (O.terminal dm) (O.terminal_compact dm)
    E.word.roots E.word.regular
  have hi := (h 1 one_pos le_rfl).1
  have hv : (seed o D C).sectionValue (seed o D C).r 1 =
      fun g ↦ D.weight g ^ 2 := by
    ext g
    rw [Seed.sectionValue,(seed o D C).weight g,sq,← Real.exp_add,one_mul]
  rw [E.word.product,hv] at hi
  exact (integrable_map_measure hi.aestronglyMeasurable
    (continuous_subtypeVal.inv.measurable.aemeasurable)).mp hi

include O in
theorem Expression.compact [CompactSpace M] (E : Expression D O)
    {ε : ℝ} (he : 0 < ε) : IsCompact {l : L | ε ≤ density D l} := by
  have : LocallyCompactSpace L := O.split.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology L := Topology.IsInducing.subtypeVal.secondCountableTopology
  have := O.right_invariant (O.dl (probability M))
  refine compact_level D _ ?_ (E.integral (probability M)) he
  have hh : D.weight = fun g ↦ Real.exp (half R (C.H (D.β g))) := funext (weight C D)
  rw [hh]
  exact ((half R).continuous.comp (C.H_cont.comp D.cont_β)).rexp

end BMSZ.Analysis.Positive.ClassicalRoots
