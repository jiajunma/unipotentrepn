import CombUnipotent.Analytic.ChainLoci

/-! # The closed power rank bound and orbit recovery -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Orbit BMSZ.Orbit.Jordan Module LinearMap

theorem chain_orbit_profile {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T U
    : Module.End ℂ V} (hu : U ∈ chainOrbit T) (i : ℕ) :
    powerRank U i = powerRank T i := by
  obtain ⟨e, h⟩ := hu
  exact (Jordan.ranks_of_similar (T := T) (U := U) (f := e) h i).symm

theorem chain_orbit_closed_bound {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) :
    @IsClosed _ (Zariski.topology (Module.End ℂ V)) (chainRankCeiling T) := by
  letI := Zariski.topology (Module.End ℂ V)
  apply isOpen_compl_iff.mp
  intro U hU
  change ¬ ∀ i, powerRank U i ≤ powerRank T i at hU
  obtain ⟨i, hi⟩ := not_forall.mp hU
  obtain ⟨f, hf, hU1, hlower⟩ := Zariski.lower U i
  refine ⟨f, hf, ?_, ?_⟩
  · rw [hU1]
    exact one_ne_zero
  · intro S hS
    change ¬ ∀ j, powerRank S j ≤ powerRank T j
    intro h
    exact hi ((hlower S hS).trans (h i))

theorem chain_orbit_recovery {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    U : Module.End ℂ V} (ht : IsNilpotent T) (h : ∀ i, powerRank U i = powerRank T i) :
    U ∈ chainOrbit T := by
  obtain ⟨m, hm⟩ := ht
  have hu : IsNilpotent U := by
    refine ⟨m, ?_⟩
    apply LinearMap.range_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    change powerRank U m = 0
    rw [h m]
    simp [powerRank, hm]
  exact Jordan.similar_of_ranks (T := T) (U := U) ⟨m, hm⟩ hu (fun i ↦ (h i).symm)

end BMSZ.Counting.Analytic
