import CombUnipotent.Homogeneous.SecondSummand

/-! # Rank conservation on the whole first image -/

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
  {A : AC.Generator s ys} {B : AC.Generator (dualCover t) xs}
  {v : AC.KGroup (dualCover t) xs}
  {L : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs}

open Stabilizer

variable {U K : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Group K]
  {R : ClassicalSpace U} {r : Cover K R}
  {zs : DualPart} {l : (orbitRanks R zs).points} {g : U →ₗ[ℂ] W}
  (hd : P.IsHoweDual C)
  (hf : f ∈ AC.incident P C i j) (hg : g ∈ AC.incident R P j l)
  (ho : Function.Surjective f ∨ Function.Surjective g)

variable {M : AC.KGroup (dualCover t) xs →+ AC.KGroup (dualCover r) zs}
  (hL : AC.OnGenerators L) (hM : AC.OnGenerators M)
  (huniq : ∀ k, (AC.incident R P k l).Nonempty → k = j)
  (hsur : ∀ (i : (orbitRanks C ys).points) f, f ∈ AC.incident P C i j →
    Function.Surjective f ∨ Function.Surjective g)

def testRank (s : Cover G C) (i : (orbitRanks C ys).points) :
    AC.KGroup s ys →ₗ[ℤ] ℤ :=
  (FunLike.evalLinearMap ℤ ((orbitRanks C ys).points →₀ ℤ) i).comp (ranks s ys)

include hL in
theorem no_incidence_rank (hn : ∀ i : (orbitRanks C ys).points,
    ¬ (AC.incident P C i j).Nonempty) (x : AC.KGroup s ys) :
    ranks (dualCover t) xs (L x) j = 0 := by
  have he : (testRank (dualCover t) j).comp L.toIntLinearMap = 0 := by
    apply class_ext (P := full s (orbitRanks C ys))
    exact fun D ↦ ranks_zero (A := D) hL (hn D.base)
  exact LinearMap.congr_fun he x

include hd hg huniq hsur hL hM in
theorem rank_conservation (x : AC.KGroup s ys) :
    ranks (dualCover r) zs (M (L x)) l = ranks (dualCover t) xs (L x) j := by
  have he : (testRank (dualCover r) l).comp (M.toIntLinearMap.comp L.toIntLinearMap) =
      (testRank (dualCover t) j).comp L.toIntLinearMap := by
    apply class_ext (P := full s (orbitRanks C ys))
    exact second_entry hd hg hL hM huniq hsur
  exact LinearMap.congr_fun he x

end BMSZ.Homogeneous
