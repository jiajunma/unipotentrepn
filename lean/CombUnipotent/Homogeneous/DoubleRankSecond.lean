import CombUnipotent.Homogeneous.DoubleRankIntegral
import CombUnipotent.Homogeneous.DoubleRankExtension

/-! # The second rank formula in the full complex group -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles

variable {V W U G H K : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [Group G] [Group H] [Group K]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {R : ClassicalSpace U}
  {s : Cover G C} {t : Cover H P} {r : Cover K R}
  {xs ys zs : DualPart} {b : Analysis.Kind}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ U]

/-- On the doubled orbit the second lift of any first prediction
has the first rank at its unique predecessor, or zero if absent. -/
theorem second_rank_at (s : Cover G C) (t : Cover H P) (r : Cover K R)
    (b : Analysis.Kind) (xs : DualPart) (hs : AC.ClassicalCover s)
    (ht : AC.ClassicalCover t) (hu : AC.ClassicalCover r) :
    SecondRankFormula s t r b xs hs ht hu := by
  intro hd hb hr hG hp hw D M hD hM x l
  have u := regular_transfer hd hG.1 hs ht
  have v := second_unique hr hG hp hw ht hu
  obtain ⟨L,hL,rfl⟩ := integral_model hs ht u hD
  obtain ⟨N,hN,rfl⟩ := integral_model (dual_classical ht) hu v hM
  let d := transferComplex hs ht L
  let m := transferComplex (dual_classical ht) hu N
  have e : (orbitRank (dualCover r) l).comp (m.comp d) = (incidentRank t xs l).comp d := by
    refine extend_test hs (fun y ↦ ?_)
    simp only [d,m,LinearMap.comp_apply,transfer_extend,incidentRank,LinearMap.sum_apply,
      orbitRank_extend]
    exact_mod_cast second_rank_integral hd hb hr hG hp hw hL hN y l
  exact LinearMap.congr_fun e x

end BMSZ.Homogeneous
