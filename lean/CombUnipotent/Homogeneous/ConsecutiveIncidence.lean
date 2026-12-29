import CombUnipotent.Homogeneous.IntermediateCover

/-! # From the complete two-step incidence to detection on both ordered groups -/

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

/-- Each intermediate orbit in the first correspondence occurs under a second
target. The target determines this intermediate orbit and at least one of the
two joint maps is onto. -/
def Consecutive (C : ClassicalSpace V) (P : ClassicalSpace W) (R : ClassicalSpace U)
    (ys xs zs : DualPart) : Prop :=
  ∀ j : (orbitRanks P xs).points, (∃ i : (orbitRanks C ys).points,
      (AC.incident P C i j).Nonempty) →
    ∃ (l : (orbitRanks R zs).points) (g : U →ₗ[ℂ] W), g ∈ AC.incident R P j l ∧
      (∀ k, (AC.incident R P k l).Nonempty → k = j) ∧
      ∀ (i : (orbitRanks C ys).points) f, f ∈ AC.incident P C i j →
        Function.Surjective f ∨ Function.Surjective g

variable (hc : Consecutive C P R ys xs zs)

include hd hL hM hc

theorem consecutive_tests (x : AC.KGroup s ys) :
    TestsRanks (full (dualCover t) (orbitRanks P xs)) (full (dualCover r) (orbitRanks R zs))
      M (L x) := by
  intro j
  by_cases hn : ∃ i : (orbitRanks C ys).points, (AC.incident P C i j).Nonempty
  · obtain ⟨l,g,hg,hu,ho⟩ := hc j hn
    exact Or.inr ⟨l,rank_conservation hd hg hL hM hu ho x,quotient_bound hM hu⟩
  exact Or.inl (no_incidence_rank hL (not_exists.mp hn) x)

theorem consecutive_detection (x : AC.KGroup s ys) {y : AC.KGroup (dualCover t) xs}
    (hy : 0 ≤ y) (hp : y ≤ L x) (hz : M y = 0) : y = 0 :=
  integral_detection (consecutive_tests hd hL hM hc x) hy hp hz

theorem consecutive_complex (ht : AC.ClassicalCover t) (hr : AC.ClassicalCover r)
    (x : AC.KGroup s ys) {y : Classes (orbitBundles (dualCover t) xs)}
    (hy : (classOrder (orbitBundles (dualCover t) xs)).le 0 y)
    (hp : (classOrder (orbitBundles (dualCover t) xs)).le y
      (AC.Bundles.extend (dual_classical ht) xs (L x))) (hn : y ≠ 0) :
    transferComplex (dual_classical ht) hr M y ≠ 0 :=
  transfer_detection _ _ (consecutive_tests hd hL hM hc x) hy hp hn

end BMSZ.Homogeneous
