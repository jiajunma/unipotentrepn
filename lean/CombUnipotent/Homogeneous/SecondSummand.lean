import CombUnipotent.Homogeneous.KernelVacuum

/-! # Ranks of individual first summands in the second geometric lift -/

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

include hM

include huniq in
theorem second_off {k : (orbitRanks P xs).points} (hu : AC.Summand A t k v)
    (hk : k ≠ j) : ranks (dualCover r) zs (M v) l = 0 := by
  by_cases hn : (AC.incident P C A.base k).Nonempty
  · obtain ⟨f,hf⟩ := hn
    obtain ⟨D,hd,rfl,_⟩ := hu.2 f hf
    apply ranks_zero (A := D) hM
    exact fun hh ↦ hk (hd.symm.trans (huniq _ hh))
  rw [hu.1 hn,map_zero,map_zero]
  rfl

include hd hg hsur in
theorem second_at (hu : AC.Summand A t j v) :
    ranks (dualCover r) zs (M v) l = ranks (dualCover t) xs v j := by
  by_cases hn : (AC.incident P C A.base j).Nonempty
  · obtain ⟨f,hf⟩ := hn
    obtain ⟨D,hd',rfl,hq⟩ := hu.2 f hf
    have he := second_relations hd hf hg (hsur _ _ hf) (B := D) ⟨hd',hq⟩
    rw [← hd'] at hg ⊢
    exact (entry_rank_eq hM hg he).trans (ranks_base D).symm
  rw [hu.1 hn,map_zero,map_zero,map_zero]
  rfl

include hd hg huniq hsur hL in
theorem second_entry (A : AC.Generator s ys) :
    ranks (dualCover r) zs (M (L (entryClass A))) l =
      ranks (dualCover t) xs (L (entryClass A)) j := by
  obtain ⟨u,hu,he⟩ := hL A
  rw [entryClass,he,ranks_sum hu,map_sum,map_sum,sum_apply,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · exact second_at hd hg hM hsur (hu j)
  exact fun k _ hk ↦ second_off hM huniq (hu k) hk

end BMSZ.Homogeneous
