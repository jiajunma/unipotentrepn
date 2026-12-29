import CombUnipotent.Homogeneous.DoubleRankExtra

/-! # The one-orbit contribution to a sum of incident source ranks -/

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

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem source_rank_entry (hs : AC.ClassicalCover s) (j : (orbitRanks P xs).points)
    (A : AC.Generator s ys) :
    sourceRankAt s ys j (AC.Bundles.extend hs ys (entryClass A)) =
      if (AC.incident P C A.base j).Nonempty then (finrank ℂ A.space : ℂ) else 0 := by
  let a := AC.Bundles.extend hs ys (entryClass A)
  have hoff (i : (orbitRanks C ys).points) (h : i ≠ A.base) : orbitRank s i a = 0 := by
    unfold a
    rw [orbitRank_extend]
    change (ranks s ys (entryClass A) i : ℂ) = 0
    rw [ranks_entry,Finsupp.single_eq_of_ne h,Int.cast_zero]
  rw [sourceRankAt,LinearMap.sum_apply]
  by_cases h : (AC.incident P C A.base j).Nonempty
  · have hm : A.base ∈ Finset.univ.filter (fun i ↦ (AC.incident P C i j).Nonempty) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [ite_eq_left h,Finset.sum_eq_single_of_mem A.base hm (fun i _ hi ↦ hoff i hi),
      orbitRank_extend]
    change (ranks s ys (entryClass A) A.base : ℂ) = _
    rw [ranks_base,Int.cast_natCast]
  rw [ite_eq_right h]
  apply Finset.sum_eq_zero
  intro i hi
  apply hoff
  rintro rfl
  exact h (Finset.mem_filter.mp hi).2

end BMSZ.Homogeneous
