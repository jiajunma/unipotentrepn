import CombUnipotent.Theory.FineEquivariant

/-! # Compact multiplicity is additive on strict short exact sequences -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open MeasureTheory Module
open UnitaryLift (ShortExact)
namespace FineExterior
variable {G K J : Type} [Group G] [Group K] {i : K →* G}
  {T : Action K} {U X Y : Action G}
open Analysis.OpenCell.Frechet
variable [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsProbabilityMeasure dk] [dk.IsMulLeftInvariant]
variable [FiniteDimensional ℂ T.V] (e : ShortExact U X Y) (hx : Regular i X)
  (hy : PolynormableSpace ℂ Y.V) (ht : ∀ v, Continuous fun k ↦ T.act k v)

include dk hx hy ht e

theorem surjective : Function.Surjective (post i T e.proj) := by
  intro u
  obtain ⟨b,hb⟩ := e.q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr e.onto)
  let f := LinearMap.toContinuousLinearMap (b.comp u.val.toLinearMap)
  have hf (v : T.V) : e.q (f v) = u.val v := LinearMap.congr_fun hb (u.val v)
  obtain ⟨a,ha⟩ := linearAverage dk hx ht f
  let v : Hom i T X := ⟨LinearMap.toContinuousLinearMap a,intertwines dk ha hx.poly⟩
  refine ⟨v,?_⟩
  ext x
  exact sameProjection dk ha e hy u hf x

theorem rank_add [FiniteDimensional ℂ (Hom i T X)] :
    finrank ℂ (Hom i T X) = finrank ℂ (Hom i T U) + finrank ℂ (Hom i T Y) := by
  have hr := (post i T e.proj).finrank_range_add_finrank_ker
  rw [(exact e i T).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (injective e i T),
    LinearMap.range_eq_top.mpr (surjective dk e hx hy ht),finrank_top,add_comm] at hr
  exact hr.symm

end FineExterior

end BMSZ.Theory
