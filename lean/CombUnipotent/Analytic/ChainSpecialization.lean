import CombUnipotent.Analytic.ChainLoci

/-! # Specialization of the general linear orbit -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Orbit BMSZ.Orbit.Jordan Module LinearMap

theorem chain_orbit_reverse {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T U
    : Module.End ℂ V} (hu : U ∈ chainOrbit T) :
    T ∈ chainOrbit U := by
  rcases hu with ⟨e, h⟩
  refine ⟨e.symm, ?_⟩
  intro x
  have hx := h (e.symm x)
  rw [e.apply_symm_apply] at hx
  have hx' := congrArg (fun y => e.symm y) hx
  simpa using hx'.symm

theorem chain_orbit_transitive {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T U : Module.End ℂ V} (hu : U ∈ chainOrbit T) {S : Module.End ℂ V} (hs : S ∈ chainOrbit U) :
    S ∈ chainOrbit T := by
  rcases hu with ⟨e, he⟩
  rcases hs with ⟨f, hf⟩
  refine ⟨e.trans f, fun x => ?_⟩
  exact (hf (e x)).trans (congrArg f (he x))

theorem chain_orbit_equal {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T U :
    Module.End ℂ V} (hu : U ∈ chainOrbit T) :
    chainOrbit U = chainOrbit T := by
  rcases hu with ⟨e, h⟩
  ext S
  constructor
  · intro hS
    rcases hS with ⟨g, hg⟩
    refine ⟨e.trans g, ?_⟩
    intro x
    change S (g (e x)) = g (e (T x))
    rw [hg (e x), h x]
  · intro hS
    rcases hS with ⟨g, hg⟩
    refine ⟨e.symm.trans g, ?_⟩
    intro x
    change S (g (e.symm x)) = g (e.symm (U x))
    rw [hg (e.symm x)]
    have hx : T (e.symm x) = e.symm (U x) := by
      have hx' := congrArg (fun y => e.symm y) (h (e.symm x))
      simpa using hx'.symm
    rw [hx]

theorem chain_closure_order {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T U
    : Module.End ℂ V} (hu : U ∈ chainClosure T) (i : ℕ) :
    powerRank U i ≤ powerRank T i := by
  letI := Zariski.topology (Module.End ℂ V)
  obtain ⟨f, hf, hUf, hbound⟩ := Zariski.lower U i
  have hopen : IsOpen {S : Module.End ℂ V | f S ≠ 0} := by
    intro x hx
    refine ⟨f, hf, hx, ?_⟩
    intro y hy
    exact hy
  have hUmem : U ∈ {S : Module.End ℂ V | f S ≠ 0} := by
    change f U ≠ 0
    rw [hUf]
    exact one_ne_zero
  change U ∈ closure (chainOrbit T) at hu
  obtain ⟨S, hS, hST⟩ := mem_closure_iff.mp hu _ hopen hUmem
  rcases hST with ⟨e, he⟩
  calc
    powerRank U i ≤ powerRank S i := hbound S hS
    _ = powerRank T i :=
      (Jordan.ranks_of_similar (T := T) (U := S) (f := e) he i).symm

theorem chain_ceiling_nilpotent {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T U : Module.End ℂ V} (ht : IsNilpotent T) (hu : U ∈ chainRankCeiling T) :
    IsNilpotent U := by
  obtain ⟨m, hm⟩ := ht
  have hT : powerRank T m = 0 := by
    simp [powerRank, hm]
  have hU : powerRank U m ≤ powerRank T m := hu m
  rw [hT] at hU
  have hU0 : powerRank U m = 0 := Nat.le_zero.mp hU
  have hrange : LinearMap.range (U ^ m) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    exact hU0
  exact ⟨m, LinearMap.range_eq_bot.mp hrange⟩

theorem chain_rank_ceiling_nested {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T U : Module.End ℂ V} (hu : U ∈ chainRankCeiling T) :
    chainRankCeiling U ⊆ chainRankCeiling T := by
  intro S hS i
  exact (hS i).trans (hu i)

end BMSZ.Counting.Analytic
