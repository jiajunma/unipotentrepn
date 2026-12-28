import CombUnipotent.Theory.WavefrontGermNormalize

/-! # Integration of compact tests in the order used by the induced character -/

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

theorem compact_pair (f : U.G → ℂ) (hs : HasCompactSupport f) (t : U.native.K) :
    HasCompactSupport (fun z : LeviRadical u ↦ f (pairMap u z * t.val)) := by
  have hp := (Homeomorph.mulRight t.val).isProperMap.comp (pair_proper u)
  apply HasCompactSupport.of_support_subset_isCompact (hp.isCompact_preimage hs.isCompact)
  exact fun _ hz ↦ subset_tsupport f hz

theorem integrate_pair (f : U.G → ℂ) (hf : Continuous f) (hs : HasCompactSupport f)
    (t : U.native.K) :
    (∫ p : u.frame.native.par.P, f (p.val * t.val) ∂(dl.prod dn).map (splitPair u)) =
      ∫ l : Levi u, ∫ n : u.frame.native.par.N, f (l.val * n.val * t.val) ∂dn ∂dl := by
  let N := u.frame.native.par.N
  let : LocallyCompactSpace N := (radical_closed u).locallyCompactSpace
  let : LocallyCompactSpace (Levi u) := (levi_isClosed u).locallyCompactSpace
  let : SecondCountableTopology N :=
    inferInstanceAs (SecondCountableTopology (N : Set U.G))
  let : SecondCountableTopology (Levi u) :=
    inferInstanceAs (SecondCountableTopology (Levi u : Set U.G))
  have ht : Continuous (fun p : u.frame.native.par.P ↦ f (p.val * t.val)) :=
    hf.comp (continuous_subtypeVal.mul continuous_const)
  rw [integral_map (split_continuous u).measurable.aemeasurable ht.aestronglyMeasurable]
  have h := hf.comp ((pair_proper u).continuous.mul (continuous_const (y := t.val)))
  exact integral_prod _ (h.integrable_of_hasCompactSupport (compact_pair u f hs t))

theorem disintegrate (e : staged u dl dn = U.dg) (f : U.G → ℂ)
    (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ g, f g ∂U.dg) = ∫ t : U.native.K, ∫ l : Levi u,
      ∫ n : u.frame.native.par.N, f (l.val * n.val * t.val) ∂dn ∂dl ∂U.dk := by
  let P := u.frame.native.par.P
  let : LocallyCompactSpace P := (flag_closed u).locallyCompactSpace
  let : SecondCountableTopology P :=
    inferInstanceAs (SecondCountableTopology (P : Set U.G))
  have := split_haar u dl dn
  have hm := (proper_factor (P := P) (i := U.native.K.subtype)
    (flag_closed u) continuous_subtypeVal).continuous.measurable
  have hi : Integrable f (staged u dl dn) := by
    rw [e]
    exact hf.integrable_of_hasCompactSupport hs
  rw [← e,staged,integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_prod_symm (fun z ↦ f (Iwasawa.factor P U.native.K.subtype z)) (hi.comp_measurable hm)]
  exact integral_congr_ae (Eventually.of_forall (integrate_pair u dl dn f hf hs))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
