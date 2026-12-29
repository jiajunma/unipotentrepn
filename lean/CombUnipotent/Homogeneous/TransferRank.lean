import CombUnipotent.Homogeneous.TransferDetection

/-! # The rank of each orbit summand in (4.19) -/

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

abbrev ranks (s : Cover G C) (ys : DualPart) := (full s (orbitRanks C ys)).weak

abbrev entryClass (A : AC.Generator s ys) := (full s (orbitRanks C ys)).bundle A

theorem ranks_entry (A : AC.Generator s ys) :
    ranks s ys (entryClass A) = Finsupp.single A.base (finrank ℂ A.space : ℤ) :=
  (full s (orbitRanks C ys)).weak_bundle A

theorem ranks_base (A : AC.Generator s ys) :
    ranks s ys (entryClass A) A.base = (finrank ℂ A.space : ℤ) := by
  rw [ranks_entry,Finsupp.single_eq_same]

theorem ranks_summand_off (h : AC.Summand A t j v)
    {k : (orbitRanks P xs).points} (hk : k ≠ j) :
    ranks (dualCover t) xs v k = 0 := by
  by_cases hn : (AC.incident P C A.base j).Nonempty
  · obtain ⟨f,hf⟩ := hn
    obtain ⟨B,hb,rfl,_⟩ := h.2 f hf
    exact (congrArg (fun a ↦ a k) (ranks_entry B)).trans
      (Finsupp.single_eq_of_ne (show k ≠ B.base by rwa [hb]))
  rw [h.1 hn,map_zero]
  rfl

theorem ranks_sum {u : (orbitRanks P xs).points → AC.KGroup (dualCover t) xs}
    (hu : ∀ l, AC.Summand A t l (u l)) (k : (orbitRanks P xs).points) :
    ranks (dualCover t) xs (∑ l, u l) k = ranks (dualCover t) xs (u k) k := by
  rw [map_sum,sum_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  exact fun l _ h ↦ ranks_summand_off (hu l) h.symm

theorem ranks_zero (hL : AC.OnGenerators L) (hn : ¬ (AC.incident P C A.base j).Nonempty) :
    ranks (dualCover t) xs (L (entryClass A)) j = 0 := by
  obtain ⟨u,hu,he⟩ := hL A
  rw [entryClass,he,ranks_sum hu,(hu j).1 hn,map_zero]
  rfl

end BMSZ.Homogeneous
