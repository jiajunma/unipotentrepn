import CombUnipotent.Theory.WavefrontGermScale

/-! # The actual Haar measure of the parabolic in Levi and radical coordinates -/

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

theorem split_haar : ((dl.prod dn).map (splitPair u)).IsHaarMeasure := by
  let N := u.frame.native.par.N
  let : LocallyCompactSpace N := (radical_closed u).locallyCompactSpace
  let : LocallyCompactSpace (Levi u) := (levi_isClosed u).locallyCompactSpace
  let : SecondCountableTopology N :=
    inferInstanceAs (SecondCountableTopology (N : Set U.G))
  let : SecondCountableTopology (Levi u) :=
    inferInstanceAs (SecondCountableTopology (Levi u : Set U.G))
  have hp : IsProperMap (splitPair u) := (pairHomeo u).isProperMap
  have hm := hp.continuous.measurable
  apply map_haar hp (split_surjective u)
  constructor
  intro g
  obtain ⟨⟨r,t⟩,rfl⟩ := split_surjective u g
  apply Measure.ext_of_lintegral
  intro f hf
  have hf' : Measurable (fun p ↦ f (splitPair u (r,t) * p)) :=
    hf.comp (measurable_const_mul _)
  rw [lintegral_map hf (measurable_const_mul _),lintegral_map hf' hm,lintegral_map hf hm,
    lintegral_prod (fun z ↦ f (splitPair u (r,t) * splitPair u z)) (hf'.comp hm).aemeasurable,
    lintegral_prod (fun z ↦ f (splitPair u z)) (hf.comp hm).aemeasurable]
  rw [← lintegral_mul_left_eq_self (fun l ↦ ∫⁻ n, f (splitPair u (l,n)) ∂dn) r]
  apply lintegral_congr
  intro l
  have hs := u.frame.native.W.radical_normal
    (levi_le u ((Levi u).inv_mem l.prop)) t.prop
  rw [inv_inv] at hs
  let s : N := ⟨l.val⁻¹ * t.val * l.val,hs⟩
  rw [← lintegral_mul_left_eq_self (fun n ↦ f (splitPair u (r*l,n))) s]
  apply lintegral_congr
  intro n
  apply congrArg f
  apply Subtype.ext
  change r.val * t.val * (l.val * n.val) = r.val * l.val * (l.val⁻¹ * t.val * l.val * n.val)
  group

end BMSZ.Theory.WavefrontRow.Incidence.Germs
