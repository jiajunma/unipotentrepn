import CombUnipotent.Homogeneous.DoubleRankStatement

/-! # Reading the second lift on every integral class -/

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
  (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t) (hu : AC.ClassicalCover r)
  {L₁ : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+
    AC.KGroup (dualCover t) xs}
  {L₂ : AC.KGroup (dualCover t) xs →+
    AC.KGroup (dualCover r) (doubledOrbit b xs (finrank ℂ V))}
  {D : GroupOf s (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℂ] GroupOf (dualCover t) xs}
  {M : GroupOf (dualCover t) xs →ₗ[ℂ] GroupOf (dualCover r) (doubledOrbit b xs (finrank ℂ V))}

include hd hb hr hG hp hw in
/-- If the fixed second orbit has no joint point the rank vanishes.
Otherwise the full first image retains its rank there. -/
theorem second_rank_integral (h₁ : AC.OnGenerators L₁) (h₂ : AC.OnGenerators L₂)
    (x : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)))
    (l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points) :
    ranks (dualCover r) _ (L₂ (L₁ x)) l =
      ∑ j : (orbitRanks P xs).points with (AC.incident R P j l).Nonempty,
        ranks (dualCover t) xs (L₁ x) j := by
  have hR := hb.dual hr.symm
  have hu : DualPart.RegularDescent (doubledOrbit b xs (finrank ℂ V)) (finrank ℂ W) :=
    hw ▸ (hG.doubled_good hp).1
  have hc := second_shape_eq hG hp hw
  by_cases h : ∃ j : (orbitRanks P xs).points, (AC.incident R P j l).Nonempty
  · obtain ⟨j,g,hg⟩ := h
    have huniq (k) (hk : (AC.incident R P k l).Nonempty) : k = j :=
      padded_unique hr hR hu hc hk ⟨g,hg⟩
    have hj : j ∈ Finset.univ.filter (fun k ↦ (AC.incident R P k l).Nonempty) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hg⟩
    rw [Finset.sum_eq_single_of_mem j hj
      (fun k hk hn ↦ (hn (huniq k (Finset.mem_filter.mp hk).2)).elim)]
    exact rank_conservation hd hg h₁ h₂ huniq
      (fun _ _ hf ↦ either_surjective hG hp hf hg) x
  have h' := not_exists.mp h
  rw [no_incidence_rank h₂ h']
  symm
  exact Finset.sum_eq_zero fun j hj ↦ (h' j (Finset.mem_filter.mp hj).2).elim

end BMSZ.Homogeneous
