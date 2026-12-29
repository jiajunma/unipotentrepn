import CombUnipotent.Homogeneous.DoubleRankCoefficients
import CombUnipotent.Homogeneous.MarkingRanks

/-! # The weak cycle in the scalar extension of the integral signed group -/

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

/-- The weak cycle in the common signed cycle group, with the
same rank and change of coefficients as in the marked comparison. -/
def fullWeak [FiniteDimensional ℂ V] (s : Cover G C) (ys : DualPart) :
    GroupOf s ys →ₗ[ℂ] ℂ ⊗[ℤ] SYD.Cycle :=
  ((rankMap (orbitRanks C ys)).baseChange ℂ).comp (complexRank (orbitBundles s ys))

def weakAtom (a : Point) : ℂ ⊗[ℤ] SYD.Cycle := (1 : ℂ) ⊗ₜ[ℤ] Finsupp.single a 1

theorem cycle_expansion (c : SYD.Cycle) (S : Finset Point) (h : ∀ z, c z ≠ 0 → z ∈ S) :
    (1 : ℂ) ⊗ₜ[ℤ] c = ∑ i : S, (c i.val : ℂ) • weakAtom i.val := by
  have e : c = ∑ i : S, c i.val • (Finsupp.single i.val (1 : ℤ)) := by
    ext z
    rw [sum_apply]
    by_cases hz : z ∈ S
    · let j : S := ⟨z,hz⟩
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · rw [smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
      intro i _ hi
      have hne : z ≠ i.val := fun he ↦ hi (Subtype.ext he.symm)
      rw [smul_apply,Finsupp.single_eq_of_ne hne,smul_zero]
    rw [show c z = 0 from Classical.byContradiction (fun hn ↦ hz (h z hn))]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hne : z ≠ i.val := fun he ↦ hz (he.symm ▸ i.prop)
    rw [smul_apply,Finsupp.single_eq_of_ne hne,smul_zero]
  calc
    _ = (1 : ℂ) ⊗ₜ[ℤ] ∑ i : S, c i.val • Finsupp.single i.val (1 : ℤ) :=
      congrArg (fun a ↦ (1 : ℂ) ⊗ₜ[ℤ] a) e
    _ = _ := by
      rw [TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [TensorProduct.tmul_smul,Int.cast_smul_eq_zsmul,weakAtom]

variable [FiniteDimensional ℂ V]

theorem fullWeak_extend (hs : AC.ClassicalCover s) (x : AC.KGroup s ys) :
    fullWeak s ys (AC.Bundles.extend hs ys x) =
      (1 : ℂ) ⊗ₜ[ℤ] (Finsupp.mapDomain Subtype.val (ranks s ys x)) := by
  rw [fullWeak,LinearMap.comp_apply,extend_rank,LinearMap.baseChange_tmul,rankMap,
    Finsupp.lmapDomain_apply]

theorem fullWeak_expansion (hs : AC.ClassicalCover s) (x : GroupOf s ys) :
    fullWeak s ys x =
      ∑ i : (orbitRanks C ys).points, orbitRank s i x • weakAtom i.val := by
  have he : fullWeak s ys =
      ∑ i : (orbitRanks C ys).points, (orbitRank s i).smulRight (weakAtom i.val) := by
    refine extend_test hs (fun y ↦ ?_)
    rw [fullWeak_extend hs,cycle_expansion _ (orbitRanks C ys).points]
    · simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,orbitRank_extend,
        Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
    intro z hn
    by_contra h
    apply hn
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨i,rfl⟩
    exact h i.prop
  rw [he,LinearMap.sum_apply]
  rfl

end BMSZ.Homogeneous
