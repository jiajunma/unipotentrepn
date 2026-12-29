import CombUnipotent.Analytic.ChainRankBounds
import CombUnipotent.Analytic.ChainSpecialization
import CombUnipotent.Analytic.ChainRankProfile
import CombUnipotent.Analytic.ChainOrder

/-! # Relative openness and local closedness of the rank strata -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Orbit BMSZ.Orbit.Jordan Module LinearMap

theorem chain_rank_upper_open {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (k
    r : ℕ) :
    (Zariski.topology (Module.End ℂ V)).IsOpen {T | r ≤ powerRank T k} := by
  intro T hT
  obtain ⟨f, hf, hTf, hbound⟩ := Zariski.lower T k
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hTf]
    exact one_ne_zero
  · intro S hS
    exact le_trans hT (hbound S hS)

theorem chain_nilpotent_closed {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    @IsClosed _ (Zariski.topology (Module.End ℂ V)) {T : Module.End ℂ V | IsNilpotent T} := by
  letI := Zariski.topology (Module.End ℂ V)
  apply isOpen_compl_iff.mp
  intro T hT
  have hTnot : ¬ IsNilpotent T := by
    simpa only [Set.mem_compl_iff, Set.mem_setOf_eq] using hT
  have hTpow : T ^ (finrank ℂ V) ≠ 0 := by
    intro hpow
    apply hTnot
    exact ⟨finrank ℂ V, hpow⟩
  have hrank_pos : 0 < powerRank T (finrank ℂ V) := by
    apply Nat.pos_of_ne_zero
    intro hrank
    have hrange : LinearMap.range (T ^ (finrank ℂ V)) = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      exact hrank
    apply hTpow
    exact LinearMap.range_eq_bot.mp hrange
  obtain ⟨f, hf, hft, hlow⟩ := Zariski.lower T (finrank ℂ V)
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hft]
    exact one_ne_zero
  · intro S hS
    show ¬ IsNilpotent S
    intro hnil
    have hSrank : powerRank S (finrank ℂ V) = 0 := by
      simpa using chain_rank_upper hnil (finrank ℂ V)
    have hle := hlow S hS
    rw [hSrank] at hle
    exact (lt_irrefl (0 : ℕ)) (hrank_pos.trans_le hle)

theorem chain_regular_ceiling {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    : Module.End ℂ V} (ht : T ∈ chainRegular V) :
    chainRankCeiling T = {T : Module.End ℂ V | IsNilpotent T} := by
  change IsNilpotent T ∧ finrank ℂ (ker T) ≤ 1 at ht
  ext S
  constructor
  · intro hS
    exact chain_ceiling_nilpotent ht.1 hS
  · intro hS i
    rw [chain_maximal_rank ht.1 ht.2 i]
    exact chain_rank_upper hS i

theorem chain_regular_orbit {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T :
    Module.End ℂ V} (ht : T ∈ chainRegular V) :
    chainOrbit T = chainRegular V := by
  apply Set.ext
  intro U
  constructor
  · rintro ⟨e, he⟩
    change IsNilpotent U ∧ finrank ℂ (ker U) ≤ 1
    apply (chain_principal_kernel_criterion U).mp
    intro i
    exact (Jordan.ranks_of_similar (T := T) (U := U) (f := e) he i).symm.trans
      (chain_maximal_rank ht.1 ht.2 i)
  · intro hU
    obtain ⟨e, he⟩ := chain_principal_similarity ht.1 ht.2 hU.1 hU.2 rfl
    exact ⟨e, he⟩

theorem chain_regular_extremal {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (hp : 0 < finrank ℂ V) :
    T ∈ chainRegular V ↔ IsNilpotent T ∧ T ^ (finrank ℂ V - 1) ≠ 0 := by
  change (IsNilpotent T ∧ finrank ℂ (LinearMap.ker T) ≤ 1) ↔
    (IsNilpotent T ∧ T ^ (finrank ℂ V - 1) ≠ 0)
  constructor
  · rintro ⟨hn, hk⟩
    exact ⟨hn, (chain_principal_longest hn hp).2 hk⟩
  · rintro ⟨hn, hpow⟩
    exact ⟨hn, (chain_principal_longest hn hp).1 hpow⟩

end BMSZ.Counting.Analytic
