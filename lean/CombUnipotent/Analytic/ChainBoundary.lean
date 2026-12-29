import CombUnipotent.Analytic.ChainHomDimension
import CombUnipotent.Analytic.ChainRigidity
import CombUnipotent.Analytic.ChainSpecialization

/-! # Dimensions on the boundary of a general linear orbit -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting

theorem chain_intertwiner_mono {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T U : Module.End ℂ V} (h : ∀ i, powerRank U i ≤ powerRank T i) {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] {S : Module.End ℂ W} (hs : IsNilpotent S) :
    finrank ℂ (ker (Neutral.difference S T)) ≤ finrank ℂ (ker (Neutral.difference S U)) := by
  obtain ⟨m, hm⟩ := hs
  rw [chain_intertwiner_dimension hm T, chain_intertwiner_dimension hm U]
  exact chain_order_pairing h S m

theorem chain_centralizer_interval {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T U : Module.End ℂ V} (ht : IsNilpotent T) (h : ∀ i, powerRank U i ≤ powerRank T i) :
    finrank ℂ (ker (Neutral.difference T T)) ≤ finrank ℂ (ker (Neutral.difference T U)) ∧
      finrank ℂ (ker (Neutral.difference T U)) ≤ finrank ℂ (ker (Neutral.difference U U)) := by
  obtain ⟨m, hm⟩ := ht
  have hmu : U ^ m = 0 := chain_order_nilpotent h hm
  rw [chain_centralizer_square hm, chain_centralizer_square hmu,
    chain_intertwiner_dimension hm U]
  exact chain_order_square_interval h m

theorem chain_centralizer_order {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T U : Module.End ℂ V} (ht : IsNilpotent T) (h : ∀ i, powerRank U i ≤ powerRank T i) :
    finrank ℂ (ker (Neutral.difference T T)) ≤ finrank ℂ (ker (Neutral.difference U U)) := by
  obtain ⟨m, hm⟩ := ht
  have hmu := chain_order_nilpotent h hm
  rw [chain_centralizer_square hm, chain_centralizer_square hmu]
  exact chain_order_square_mono h m

theorem chain_centralizer_equality {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T U : Module.End ℂ V} (ht : IsNilpotent T) (h : ∀ i, powerRank U i ≤ powerRank T i) :
    finrank ℂ (ker (Neutral.difference T T)) = finrank ℂ (ker (Neutral.difference U U)) ↔ U ∈
      chainOrbit T := by
  obtain ⟨m, hm⟩ := ht
  have hmu : U ^ m = 0 := chain_order_nilpotent h hm
  rw [chain_centralizer_square hm, chain_centralizer_square hmu]
  constructor
  · intro he
    exact chain_order_square_orbit h hm he
  · intro hu
    apply (chain_order_square_equality h hm).mpr
    have hu' : ∃ f : V ≃ₗ[ℂ] V, ∀ x, U (f x) = f (T x) := hu
    obtain ⟨e, he⟩ := hu'
    intro i
    exact Jordan.ranks_of_similar (T := T) (U := U) (f := e) he i

theorem chain_centralizer_strict {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T U : Module.End ℂ V} (ht : IsNilpotent T) (h : ∀ i, powerRank U i ≤ powerRank T i) (hne : U
    ∉ chainOrbit T) :
    finrank ℂ (ker (Neutral.difference T T)) < finrank ℂ (ker (Neutral.difference U U)) := by
  obtain ⟨m, hm⟩ := ht
  have hmu : U ^ m = 0 := chain_order_nilpotent h hm
  rw [chain_centralizer_square hm, chain_centralizer_square hmu]
  have hle := chain_order_square_mono h m
  by_contra hlt
  apply hne
  apply chain_order_square_orbit h hm
  omega

theorem chain_closure_nilpotent {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T U : Module.End ℂ V} (ht : IsNilpotent T) (hu : U ∈ chainClosure T) :
    IsNilpotent U := by
  exact chain_ceiling_nilpotent ht (chain_closure_order hu)

theorem chain_boundary_strict {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    U : Module.End ℂ V} (ht : IsNilpotent T) (hu : U ∈ chainClosure T) (hne : U ∉ chainOrbit T) :
    finrank ℂ (ker (Neutral.difference T T)) + 2 ≤ finrank ℂ (ker (Neutral.difference U U)) := by
  obtain ⟨m, hm⟩ := ht
  have h : ∀ i, powerRank U i ≤ powerRank T i := chain_closure_order hu
  have hmu : U ^ m = 0 := chain_order_nilpotent h hm
  rw [chain_centralizer_square hm, chain_centralizer_square hmu]
  have hle := chain_order_square_mono h m
  have hneSum : (∑ i ∈ Finset.range m, column T i ^ 2) ≠
      (∑ i ∈ Finset.range m, column U i ^ 2) := by
    intro he
    exact hne (chain_order_square_orbit h hm he)
  obtain ⟨kT, hkT⟩ := chain_square_linear_gap T m
  obtain ⟨kU, hkU⟩ := chain_square_linear_gap U m
  have hcolT := chain_column_dimension hm
  have hcolU := chain_column_dimension hmu
  omega

theorem chain_boundary_rank_witness {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T U : Module.End ℂ V} (ht : IsNilpotent T) (hu : U ∈ chainClosure T) (hne : U ∉ chainOrbit
    T) :
    ∃ k < finrank ℂ V, powerRank U k < powerRank T k := by
  have h : ∀ i, powerRank U i ≤ powerRank T i := chain_closure_order hu
  by_contra hn
  have hEq : ∀ i, powerRank T i = powerRank U i := by
    intro i
    by_cases hi : i < finrank ℂ V
    · have hnot : ¬ powerRank U i < powerRank T i := by
        intro hlt
        exact hn ⟨i, hi, hlt⟩
      have hle := h i
      omega
    · have hb := chain_rank_upper ht i
      have hle := h i
      omega
  have hu' : IsNilpotent U := chain_ceiling_nilpotent (U := U) ht (by
    intro i
    exact h i)
  exact hne (Jordan.similar_of_ranks ht hu' hEq)

theorem chain_closure_mutual {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    U : Module.End ℂ V} (ht : IsNilpotent T) (hu : U ∈ chainClosure T) (hv : T ∈ chainClosure U) :
    chainOrbit T = chainOrbit U := by
  have h : ∀ i, powerRank U i ≤ powerRank T i := chain_closure_order hu
  have h' : ∀ i, powerRank T i ≤ powerRank U i := chain_closure_order hv
  have heq : ∀ i, powerRank T i = powerRank U i := fun i => le_antisymm (h' i) (h i)
  have hUnil : IsNilpotent U := chain_ceiling_nilpotent ht h
  have hmem : U ∈ chainOrbit T := Jordan.similar_of_ranks ht hUnil heq
  exact (chain_orbit_equal hmem).symm

end BMSZ.Counting.Analytic
