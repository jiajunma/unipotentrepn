import CombUnipotent.Theory.WavefrontGermUnique

/-! # A homeomorphism onto the actual closed parabolic -/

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

theorem split_continuous : Continuous (splitPair u) := by
  unfold splitPair pairMap
  fun_prop

theorem split_open : IsOpenMap (splitPair u) := by
  let P := u.frame.native.par.P
  let N := u.frame.native.par.N
  let : LocallyCompactSpace P := (flag_closed u).locallyCompactSpace
  let : LocallyCompactSpace N := (radical_closed u).locallyCompactSpace
  let : LocallyCompactSpace (Levi u) := (levi_isClosed u).locallyCompactSpace
  let : SecondCountableTopology N :=
    inferInstanceAs (SecondCountableTopology (N : Set U.G))
  let : SecondCountableTopology (Levi u) :=
    inferInstanceAs (SecondCountableTopology (Levi u : Set U.G))
  let i : Levi u →* P := Subgroup.inclusion (levi_le u)
  let j : N →* P := Subgroup.inclusion (radical_le u)
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  have hj : Continuous j := continuous_subtypeVal.subtype_mk _
  apply open_multiply i j hi hj
  intro x
  obtain ⟨⟨l,n⟩,he⟩ := split_surjective u x
  exact ⟨l,n,he.symm⟩

def pairHomeo : LeviRadical u ≃ₜ u.frame.native.par.P :=
  (Equiv.ofBijective (splitPair u) ⟨split_injective u,split_surjective u⟩).toHomeomorphOfContinuousOpen
    (split_continuous u) (split_open u)

theorem pair_proper : IsProperMap (pairMap u) :=
  (flag_closed u).isClosedEmbedding_subtypeVal.isProperMap.comp (pairHomeo u).isProperMap

end BMSZ.Theory.WavefrontRow.Incidence.Germs
