import CombUnipotent.Homogeneous.DoubleRankCoefficients

/-! # The exact transition matrix for each specified signature -/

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
  (hd : P.IsHoweDual C) (hb : Realizes P b) (hr : R.IsHoweDual P)
  (hG : Good b xs (finrank ℂ V)) (hp : Partition (Orbit.orthogonal b) xs)
  (hw : xs.sum = finrank ℂ W)
  {i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points}
  {l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points}

include hd hb hr hG hp hw in
/-- Evaluate the composite incidence matrix in either order.
No intermediate contribution is counted twice, because the
second predecessor at a given signature is unique. -/
theorem path_weight
    (v : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points → ℂ)
    (l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points) :
    (∑ j : (orbitRanks P xs).points with (AC.incident R P j l).Nonempty,
      ∑ i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points
        with (AC.incident P C i j).Nonempty, v i) =
      ∑ i, (rankUnit (passes b xs i.val P.gradingSignature l.val) : ℂ) * v i := by
  have h₁ (j : (orbitRanks P xs).points) :
      (∑ i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points
        with (AC.incident P C i j).Nonempty, v i) =
      ∑ i, if (AC.incident P C i j).Nonempty then v i else 0 := Finset.sum_filter _ _
  simp_rw [h₁]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : passes b xs i.val P.gradingSignature l.val
  · obtain ⟨j,hj,hi⟩ := (joint_path hd hb hr hG hp hw).mpr h
    have hx : j ∈ Finset.univ.filter (fun k ↦ (AC.incident R P k l).Nonempty) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    have hu : DualPart.RegularDescent (doubledOrbit b xs (finrank ℂ V)) (finrank ℂ W) :=
      hw ▸ (hG.doubled_good hp).1
    rw [Finset.sum_eq_single_of_mem j hx,ite_eq_left hi,rankUnit,ite_eq_left h,
      Int.cast_one,one_mul]
    intro k hk hn
    exact (hn (padded_unique hr (hb.dual hr.symm) hu (second_shape_eq hG hp hw)
      (Finset.mem_filter.mp hk).2 hj)).elim
  rw [rankUnit,ite_eq_right h,Int.cast_zero,zero_mul]
  refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right ?_
  exact fun hi ↦ h ((joint_path hd hb hr hG hp hw).mp ⟨j,(Finset.mem_filter.mp hj).2,hi⟩)

end BMSZ.Homogeneous
