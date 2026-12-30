import CombUnipotent.Theory.JAMSCompactSeries

/-! # Compact parameter estimates and weak differentiation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory Filter Topology

theorem mean_pair_joint_integrand {G : Type} [TopologicalSpace G] {V : Type} [AddCommGroup V]
    [Module ℂ V] [TopologicalSpace V] (A : G → V →L[ℂ] V) (h : Continuous fun z : V × G ↦ A z.2
    z.1) {B : Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) :
    Continuous (Function.uncurry (fun z : V × V ↦ fun g ↦ B (A g z.1) (A g z.2))) := by
  exact hc.comp ((h.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
    (h.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

theorem series_compact_joint {K : Type} [TopologicalSpace K] [CompactSpace K] {V : Type}
    [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V] [PolynormableSpace ℂ V]
    [FirstCountableTopology V] [CompleteSpace V] (A : K → V →L[ℂ] V) (h : ∀ x, Continuous fun k ↦ A
    k x) :
    Continuous (fun p : V × K ↦ A p.2 p.1) := by
  haveI : BaireSpace V := OpenCell.frechet_baire V
  have he : Equicontinuous (fun k x ↦ A k x) :=
    (PolynormableSpace.banach_steinhaus (𝓕:=A)
      (fun x ↦ (isCompact_range (h x)).isVonNBounded ℂ)).equicontinuous
  apply continuous_iff_continuousAt.mpr
  intro p
  have hd : Tendsto (fun t : V × K ↦ A t.2 p.1) (𝓝 p) (𝓝 (A p.2 p.1)) :=
    ((h p.1).comp continuous_snd).continuousAt
  refine hd.congr_uniformity ?_
  rw [tendsto_def]
  intro U hU
  filter_upwards [continuous_fst.continuousAt.eventually (he p.1 U hU)] with q hq
  exact hq q.2

theorem series_frechet_orbits {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hc : TypeACW unitaryMatrix X d) (C : Set
    (Unitary cv z)) (x : X.V) :
    Continuous (fun g : C ↦ operators X g.val x) := by
  exact (hc.2.2.2.1 x).comp continuous_subtype_val

theorem series_joint_of_compact {G W : Type} [TopologicalSpace G] [FirstCountableTopology G]
    [TopologicalSpace W] [FirstCountableTopology W] (A : G → W → W) (h : ∀ C : Set G, IsCompact C →
    Continuous (fun p : W × C ↦ A p.2 p.1)) :
    Continuous (fun p : W × G ↦ A p.2 p.1) := by
  rw [CompactlyCoherentSpace.isCoherentWith.continuous_iff]
  intro S hS
  rw [continuousOn_iff_continuous_domRestrict]
  let C := Prod.snd '' S
  let t : S → C := fun p ↦ ⟨p.val.2, Set.mem_image_of_mem _ p.property⟩
  have ht : Continuous t := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  exact (h C (IsCompact.image hS continuous_snd)).comp ((continuous_fst.comp continuous_subtype_val).prodMk ht)

theorem series_weak_commutes {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [SeparatingDual ℂ V] {U : ℝ → V →L[ℂ] V} {H : Module.End ℂ V} (h : WeakFlow U H) (v : V) (t :
    ℝ) :
    U t (H v) = H (U t v) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  exact (weak_right h v L t).unique (weak_left h v L t)

theorem series_weak_diagonal {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {U : ℝ →
    V →L[ℂ] V} {H : Module.End ℂ V} (h : WeakFlow U H) (hu : ∀ x, Continuous (fun t ↦ U t x)) {B :
    Positive.Form V} (hc : Continuous fun z : V × V ↦ B z.1 z.2) (hp : ∀ x, Positive.Nonnegative (B
    x x)) (v : V) (t : ℝ) :
    HasDerivAt (fun s ↦ B (U s v) (U s v)) (B (U t (H v)) (U t v) + B (U t v) (U t (H v))) t := by
  exact weak_form_derivative h hu hc hp (ContinuousLinearMap.id ℂ V) (ContinuousLinearMap.id ℂ V) v v t

theorem compact_parameter_continuous {G : Type} [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {C : Set G} (hC :
    IsCompact C) [LocallyCompactSpace G] {W : Type} [TopologicalSpace W] [FirstCountableTopology W]
    (f : W → G → ℂ) (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x ↦ ∫ g in C, f x g ∂μ) := by
  rw [CompactlyCoherentSpace.isCoherentWith.continuous_iff]
  intro S hS
  rw [continuousOn_iff_continuous_domRestrict]
  obtain ⟨M, hM⟩ := (hS.prod hC).bddAbove_image hf.norm.continuousOn
  change Continuous (fun x : S ↦ ∫ g in C, f x.val g ∂μ)
  rw [continuous_iff_continuousAt]
  intro x₀
  apply continuousAt_of_dominated (bound := fun _ ↦ M)
  · filter_upwards with x
    exact (show Continuous (f x.val) from
      hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards with x
    filter_upwards [ae_restrict_mem hC.measurableSet] with g hg
    exact hM (Set.mem_image_of_mem _ (Set.mk_mem_prod x.property hg))
  · exact integrableOn_const hC.measure_ne_top
  · filter_upwards with g
    exact (show Continuous (fun x : S ↦ f x.val g) from
      hf.comp (continuous_subtype_val.prodMk continuous_const)).continuousAt

end BMSZ.Theory.Paper.JAMS
