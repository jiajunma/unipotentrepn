import CombUnipotent.Homogeneous.GeometricAdmissibility

/-! # Identity of the integral and complex rank tests on the effective cone -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}

variable (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)
open Fock OrbitFibre Orbit.Levi

open AC.Bundles

theorem extend_fibre (x : AC.KGroup s ys) :
    classicalComplex hs ys (AC.Bundles.extend hs ys x) = (1 : ℂ) ⊗ₜ[ℤ] x := by
  rw [extend_pure,classicalComplex,fibreComplex_tmul]
  exact congrArg (fun z ↦ (1 : ℂ) ⊗ₜ[ℤ] z) ((classicalOrder hs ys).apply_symm_apply x)

theorem extend_line (e : Cycle.Datum s ((orbitRanks C ys).matrix i)) :
    AC.Bundles.extend hs ys (Stabilizer.atom e) = linePoint hs ⟨i,e⟩ := by
  apply (classicalComplex hs ys).injective
  exact (extend_fibre hs _).trans (orbitLine_complex hs e).symm

theorem extend_rank (x : AC.KGroup s ys) :
    complexRank (orbitBundles s ys) (AC.Bundles.extend hs ys x) =
      (1 : ℂ) ⊗ₜ[ℤ] (Stabilizer.full s (orbitRanks C ys)).weak x := by
  rw [extend_pure,complexRank,LinearMap.baseChange_tmul,← classicalOrder_rank hs,
    (classicalOrder hs ys).apply_symm_apply]

theorem extend_vanishes {x : AC.KGroup s ys} (hx : 0 ≤ x) :
    AC.Bundles.extend hs ys x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_,fun h ↦ by rw [h,map_zero]⟩
  have hh := extend_rank hs x
  rw [h,map_zero] at hh
  apply ((Stabilizer.full s (orbitRanks C ys)).weak_effective ((Fibres.nonneg _).mp hx)).2
  exact injective_rank (hh.symm.trans (TensorProduct.tmul_zero _ _).symm)

theorem orbitLift_extend (x : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V))) :
    orbitLift hd hr hs ht (AC.Bundles.extend hs _ x) =
      AC.Bundles.extend (dual_classical ht) xs (geometricLift hd hr hs ht x) :=
  transfer_extend hs ht _ x

end BMSZ.Homogeneous
