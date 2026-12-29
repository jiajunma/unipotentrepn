import CombUnipotent.AC.TranslateKernel
import CombUnipotent.AC.SimpleGeneration
import CombUnipotent.Annihilator.Series

/-! # The PBW variety of the intersection of finitely many ideals -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable {R E : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
    (P : AV.PBW E R)

theorem variety_sInf (T : Set (TwoSidedIdeal R)) (ht : T.Finite) :
    P.variety (sInf T) = ⋃ J ∈ T, P.variety J := by
  induction T, ht using Set.Finite.induction_on with
  | empty =>
    rw [sInf_empty,P.variety_unit (TwoSidedIdeal.mem_top R)]
    simp
  | @insert J T _ _ ih =>
    rw [sInf_insert,Set.biUnion_insert,← ih]
    refine Set.Subset.antisymm (P.variety_mul ?_)
      (Set.union_subset (P.antitone inf_le_left) (P.antitone inf_le_right))
    intro a ha b hb
    exact ⟨J.mul_mem_right _ _ ha,(sInf T).mul_mem_left _ _ hb⟩

theorem variety_iInf {ι : Type} (T : ι → TwoSidedIdeal R) (ht : (Set.range T).Finite) :
    P.variety (⨅ i, T i) = ⋃ i, P.variety (T i) := by
  rw [iInf, variety_sInf _ _ ht, Set.biUnion_range]

variable [FiniteDimensional ℂ V] {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X}

omit [FiniteDimensional ℂ V] in
theorem finite_translates (h : FiniteConjugates Q) (s : Cover G Q)
    (J : TwoSidedIdeal (algebra Q)) :
    (Set.range fun k ↦ translate (image s k) J).Finite :=
  (h J).subset (by rintro _ ⟨k,rfl⟩; exact ⟨image s k,rfl⟩)

theorem variety_union (h : FiniteConjugates Q) (hi : M.Irreducible)
    (e : AV.SimpleImage M.fibre) :
    (AV.enveloping (matrixLie Q)).av M.fibre =
      ⋃ k, (AV.enveloping (matrixLie Q)).variety (translate (image s k) e.Q.ann) := by
  rw [AV.PBW.av,HC.ann_translates e hi]
  exact variety_iInf _ _ (finite_translates h s _)

end BMSZ.AC.Isometry
