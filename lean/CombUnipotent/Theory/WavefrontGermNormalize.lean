import CombUnipotent.Theory.WavefrontGermLeft

/-! # Exact Haar normalization with the specified measures on the radical and the compact subgroup -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

variable (dl : Measure (Levi u)) [dl.IsHaarMeasure]
    (dn : Measure u.frame.native.par.N) [dn.IsHaarMeasure]

def staged : Measure U.G :=
  ((((dl.prod dn).map (splitPair u)).prod U.dk).map
    (Iwasawa.factor u.frame.native.par.P U.native.K.subtype))

theorem staged_scale :
    ∃ c : NNReal, 0 < c ∧ staged u dl dn = c • U.dg := by
  have h : ∀ g : U.G, ∃ p : u.frame.native.par.P, ∃ t : U.native.K,
      g = p.val * U.native.K.subtype t := by
    intro g
    obtain ⟨p,hp,t,rfl⟩ := u.frame.native.par.compact g
    exact ⟨⟨p,hp⟩,t,rfl⟩
  have : U.dg.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self U.dg]
    infer_instance
  have := split_haar u dl dn
  exact product_haar_scale (flag_closed u) continuous_subtypeVal h
    ((dl.prod dn).map (splitPair u)) U.dk U.dg

theorem normalized_haar :
    ∃ μ : Measure (Levi u), μ.IsHaarMeasure ∧ staged u μ dn = U.dg := by
  let N := u.frame.native.par.N
  let : LocallyCompactSpace N := (radical_closed u).locallyCompactSpace
  let : LocallyCompactSpace (Levi u) := (levi_isClosed u).locallyCompactSpace
  let : SecondCountableTopology N :=
    inferInstanceAs (SecondCountableTopology (N : Set U.G))
  let : SecondCountableTopology (Levi u) :=
    inferInstanceAs (SecondCountableTopology (Levi u : Set U.G))
  let μ : Measure (Levi u) := Measure.haar
  obtain ⟨c,hc,e⟩ := staged_scale u μ dn
  refine ⟨c⁻¹ • μ,Measure.IsHaarMeasure.nnreal_smul _ (inv_ne_zero hc.ne'),?_⟩
  have hm := (split_continuous u).measurable
  have ht := (proper_factor (P := u.frame.native.par.P)
    (i := U.native.K.subtype) (flag_closed u) continuous_subtypeVal).continuous.measurable
  unfold staged at *
  rw [Measure.prod_smul_left,Measure.map_smul _ hm.aemeasurable,Measure.prod_smul_left,
    Measure.map_smul _ ht.aemeasurable,e,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
