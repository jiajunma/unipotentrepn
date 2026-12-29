import CombUnipotent.Homogeneous.ComplexDetection
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.Homogeneous.TransferPositive

/-! # Transfer of the rank test from stabilizers to actual equivariant bundles -/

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

variable (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)

theorem transfer_rank (L : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs)
    (u : (orbitBundles s ys).K) :
    (orbitBundles (dualCover t) xs).weak (transfer hs ht L u) =
      (full (dualCover t) (orbitRanks P xs)).weak (L (classicalOrder hs ys u)) := by
  rw [← classicalOrder_rank (dual_classical ht),transfer_at]

theorem transfer_tests {a : AC.KGroup s ys}
    (ha : TestsRanks (full s (orbitRanks C ys)) (full (dualCover t) (orbitRanks P xs)) L a) :
    TestsRanks (orbitBundles s ys) (orbitBundles (dualCover t) xs)
      (transfer hs ht L) ((classicalOrder hs ys).symm a) := by
  intro k
  rw [← classicalOrder_rank hs,(classicalOrder hs ys).apply_symm_apply]
  rcases ha k with h|⟨l,hl,hb⟩
  · exact Or.inl h
  refine Or.inr ⟨l,?_,?_⟩
  · rw [transfer_rank,(classicalOrder hs ys).apply_symm_apply,hl]
  intro u hu
  rw [transfer_rank,← classicalOrder_rank hs]
  apply hb
  rwa [← map_zero (classicalOrder hs ys),map_le_map_iff]

theorem transfer_detection {a : AC.KGroup s ys} {z : Classes (orbitBundles s ys)}
    (ha : TestsRanks (full s (orbitRanks C ys)) (full (dualCover t) (orbitRanks P xs)) L a)
    (hz : (classOrder (orbitBundles s ys)).le 0 z)
    (hp : (classOrder (orbitBundles s ys)).le z (AC.Bundles.extend hs ys a)) (hn : z ≠ 0) :
    transferComplex hs ht L z ≠ 0 := by
  rw [AC.Bundles.extend_pure] at hp
  exact complex_nonvanishing (transfer_tests hs ht ha) hz hp hn

end BMSZ.Homogeneous
