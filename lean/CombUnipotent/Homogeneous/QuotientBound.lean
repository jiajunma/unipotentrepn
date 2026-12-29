import CombUnipotent.Homogeneous.TransferRank
import CombUnipotent.Homogeneous.OrbitSummand

/-! # Dimension of the geometric quotient for any regular stabilizer representation -/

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

theorem JointQuotient.finrank_le (h : JointQuotient A j f B) :
    finrank ℂ B.space ≤ finrank ℂ A.space := by
  obtain ⟨_,q,hq,_⟩ := h
  exact finrank_le_finrank_of_surjective hq

theorem JointQuotient.finrank_eq (h : JointQuotient A j f B) (he : AC.relations A f = ⊥) :
    finrank ℂ B.space = finrank ℂ A.space := by
  obtain ⟨_,q,hq,hk,_⟩ := h
  exact (LinearEquiv.ofBijective q ⟨ker_eq_bot.mp (hk.trans he),hq⟩).finrank_eq.symm

theorem entry_quotient (hL : AC.OnGenerators L) (hf : f ∈ AC.incident P C A.base j) :
    ∃ D : AC.Generator (dualCover t) xs, JointQuotient A j f D ∧
      ranks (dualCover t) xs (L (entryClass A)) j = (finrank ℂ D.space : ℤ) := by
  obtain ⟨u,hu,he⟩ := hL A
  obtain ⟨D,hd,hv,hq⟩ := (hu j).2 f hf
  refine ⟨D,⟨hd,hq⟩,?_⟩
  rw [entryClass,he,ranks_sum hu,hv,← hd]
  exact ranks_base D

theorem entry_rank_le (hL : AC.OnGenerators L) (A : AC.Generator s ys)
    (j : (orbitRanks P xs).points) :
    ranks (dualCover t) xs (L (entryClass A)) j ≤ (finrank ℂ A.space : ℤ) := by
  by_cases hn : (AC.incident P C A.base j).Nonempty
  · obtain ⟨f,hf⟩ := hn
    obtain ⟨D,hd,he⟩ := entry_quotient hL hf
    rw [he]
    exact Int.ofNat_le.mpr hd.finrank_le
  rw [ranks_zero hL hn]
  exact Nat.cast_nonneg _

theorem entry_rank_eq (hL : AC.OnGenerators L) (hf : f ∈ AC.incident P C A.base j)
    (he : AC.relations A f = ⊥) :
    ranks (dualCover t) xs (L (entryClass A)) j = (finrank ℂ A.space : ℤ) := by
  obtain ⟨D,hd,hr⟩ := entry_quotient hL hf
  rw [hr,hd.finrank_eq he]

end BMSZ.Homogeneous
