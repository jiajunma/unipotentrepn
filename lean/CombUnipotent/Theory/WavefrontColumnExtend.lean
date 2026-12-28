import CombUnipotent.Theory.WavefrontColumnAverage

/-! # The character formula extends from bifinite tests by compact Peter--Weyl detection -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.QuotientDual
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G}

variable [CompactSpace K] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology K]
    (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulRightInvariant]

variable [T2Space G] [dk.IsOpenPosMeasure]

theorem extend {D : CharacterSpace G} (hD : TestConvention dk D)
    (hc : ∀ f : D.test, Continuous f.val)
    (hs : ∀ f : D.test, HasCompactSupport f.val)
    {T : D.test →ₗ[ℂ] ℂ} (hT : OrderZero T)
    (h : ∀ f : D.test, Bifinite K f.val → T f = 0) (f : D.test) : T f = 0 := by
  obtain ⟨S,hS,ho⟩ := common_support (K := K) (hs f)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let M : C((K × K) × S,ℂ) :=
    ⟨fun z ↦ f.val (move z.1 z.2.val),(hc f).comp (move_continuous.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))⟩
  let F := M.curry
  have hf (x) (hx : x ∉ S) : f.val x = 0 := by simpa only [move_one] using ho x hx 1
  have e (x : S) : f.val x = F 1 x := by
    change f.val x = f.val (move (1 : K × K) x)
    rw [move_one]
  apply hT.closure S hS f hf (F 1) e
  apply detect (dk.prod dk) (zeroSpace T S) F.continuous _ 1
  intro κ hκ hr
  let g : D.test := ⟨blend dk f.val κ,hD.2 f κ hκ hr⟩
  refine ⟨g,?_,?_,h g (blend_bifinite dk (hc f) hκ hr)⟩
  · intro x hx
    change blend dk f.val κ x = 0
    simp only [blend,ho x hx,mul_zero,integral_zero]
  intro x
  have hi : Integrable (fun z ↦ κ z • F z) (dk.prod dk) :=
    (hκ.smul F.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [ContinuousMap.integral_apply hi]
  rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
