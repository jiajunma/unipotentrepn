import CombUnipotent.Analytic.ChainCentralizer
import CombUnipotent.Analytic.ChainBoundary
import CombUnipotent.Analytic.ChainRankBounds

/-! # Centralizer strata and the regular nilpotent locus -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting

theorem chain_regular_dimension {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    :
    chainRegular V = {T : Module.End ℂ V | IsNilpotent T ∧ finrank ℂ (ker (Neutral.difference T
      T)) = finrank ℂ V} := by
  ext T
  constructor
  · rintro ⟨ht, hk⟩
    exact ⟨ht, (chain_centralizer_kernel ht).mpr hk⟩
  · rintro ⟨ht, hk⟩
    exact ⟨ht, (chain_centralizer_kernel ht).mp hk⟩

theorem chain_singular_dimension {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    :
    {T : Module.End ℂ V | IsNilpotent T} \ chainRegular V = {T : Module.End ℂ V | IsNilpotent T
      ∧ finrank ℂ V + 2 ≤ finrank ℂ (ker (Neutral.difference T T))} := by
  apply Set.ext
  intro T
  constructor
  · rintro ⟨ht, hnot⟩
    refine ⟨ht, chain_centralizer_gap ht ?_⟩
    by_contra hk
    push_neg at hk
    apply hnot
    change IsNilpotent T ∧ finrank ℂ (ker T) ≤ 1
    exact ⟨ht, hk⟩
  · rintro ⟨ht, hgap⟩
    refine ⟨ht, ?_⟩
    intro hreg
    change IsNilpotent T ∧ finrank ℂ (ker T) ≤ 1 at hreg
    have heq := (chain_centralizer_kernel (T := T) ht).2 hreg.2
    omega

theorem chain_regular_ceiling_origin {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional
    ℂ V] {T : Module.End ℂ V} (ht : IsNilpotent T) {U : Module.End ℂ V} (hu : U ∈ chainRegular V)
    (hc : U ∈ chainRankCeiling T) :
    T ∈ chainRegular V := by
  have hUdim := (chain_centralizer_kernel (T := U) hu.1).2 hu.2
  have horder := chain_centralizer_order (T := T) (U := U) ht hc
  rw [hUdim] at horder
  have hmin := (chain_centralizer_minimum (T := T) ht).1
  have hEq : finrank ℂ (ker (Neutral.difference T T)) = finrank ℂ V :=
    le_antisymm horder hmin
  exact ⟨ht, (chain_centralizer_kernel (T := T) ht).1 hEq⟩

theorem chain_critical_closure {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (ht : IsNilpotent T) :
    chainOrbit T = chainClosure T ∩ {U : Module.End ℂ V | finrank ℂ (ker (Neutral.difference U
      U)) < finrank ℂ (ker (Neutral.difference T T)) + 2} := by
  letI := Zariski.topology (Module.End ℂ V)
  apply Set.ext
  intro U
  constructor
  · intro hu
    have hc : U ∈ chainClosure T := subset_closure hu
    have hdim : finrank ℂ (ker (Neutral.difference T T)) =
        finrank ℂ (ker (Neutral.difference U U)) :=
      (chain_centralizer_equality (U := U) ht (chain_closure_order hc)).mpr hu
    refine ⟨hc, ?_⟩
    change finrank ℂ (ker (Neutral.difference U U)) <
      finrank ℂ (ker (Neutral.difference T T)) + 2
    omega
  · intro hU
    rcases hU with ⟨hc, hbound⟩
    by_contra hne
    have hstrict := chain_boundary_strict ht hc hne
    change finrank ℂ (ker (Neutral.difference U U)) <
      finrank ℂ (ker (Neutral.difference T T)) + 2 at hbound
    omega

theorem chain_critical_ceiling {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (ht : IsNilpotent T) :
    chainOrbit T = chainRankCeiling T ∩ {U : Module.End ℂ V | finrank ℂ (ker (Neutral.difference
      U U)) ≤ finrank ℂ (ker (Neutral.difference T T))} := by
  ext U
  constructor
  · intro hU
    have h : ∀ i, powerRank U i ≤ powerRank T i := fun i =>
      le_of_eq (chain_orbit_profile hU i)
    refine ⟨h, ?_⟩
    exact le_of_eq (Eq.symm ((chain_centralizer_equality ht h).2 hU))
  · intro hU
    have h : ∀ i, powerRank U i ≤ powerRank T i := hU.1
    exact (chain_centralizer_equality ht h).1
      (le_antisymm (chain_centralizer_order ht h) hU.2)

theorem chain_boundary_singular {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (ht : IsNilpotent T) {U : Module.End ℂ V} (hu : U ∈ chainClosure T) (hne
    : U ∉ chainOrbit T) :
    U ∈ {T : Module.End ℂ V | IsNilpotent T} \ chainRegular V := by
  have hUnil : IsNilpotent U := chain_closure_nilpotent ht hu
  refine ⟨hUnil, ?_⟩
  intro hreg
  change IsNilpotent U ∧ finrank ℂ (ker U) ≤ 1 at hreg
  have hUdim : finrank ℂ (ker (Neutral.difference U U)) = finrank ℂ V :=
    (chain_centralizer_kernel hUnil).2 hreg.2
  have hTmin := (chain_centralizer_minimum ht).1
  have hUstrict := chain_boundary_strict ht hu hne
  omega

theorem chain_centralizer_sublevel {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] (r : ℕ) :
    Zariski.OpenIn {T : Module.End ℂ V | IsNilpotent T} {T : Module.End ℂ V | IsNilpotent T ∧
      finrank ℂ (ker (Neutral.difference T T)) ≤ r} := by
  let U : Set (Module.End ℂ V) :=
    {T : Module.End ℂ V |
      ∃ Q : Module.End ℂ V, IsNilpotent Q ∧
        finrank ℂ (ker (Neutral.difference Q Q)) ≤ r ∧
        ∀ i, powerRank Q i ≤ powerRank T i}
  unfold Zariski.OpenIn
  refine ⟨U, ?_, ?_⟩
  · change ∀ x ∈ U, ∃ f ∈ Zariski.functions (Module.End ℂ V),
      f x ≠ 0 ∧ ∀ y, f y ≠ 0 → y ∈ U
    intro T hT
    rcases hT with ⟨Q, hQ, hQr, hQT⟩
    obtain ⟨f, hf, hfT, hcert⟩ := Zariski.certificate hQ hQT
    refine ⟨f, hf, ?_, ?_⟩
    · rw [hfT]
      exact one_ne_zero
    · intro y hy
      exact ⟨Q, hQ, hQr, hcert y hy⟩
  · ext T
    constructor
    · intro hT
      rcases hT with ⟨ht, hr⟩
      refine ⟨ht, ?_⟩
      exact ⟨T, ht, hr, fun i => le_rfl⟩
    · intro hT
      rcases hT with ⟨ht, hTU⟩
      rcases hTU with ⟨Q, hQ, hQr, hQT⟩
      exact ⟨ht, le_trans (chain_centralizer_order ht hQT) hQr⟩

theorem chain_centralizer_separation {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional
    ℂ V] {T : Module.End ℂ V} (ht : IsNilpotent T) (r : ℕ) (hr : finrank ℂ (ker
    (Neutral.difference T T)) ≤ r) :
    ∃ f ∈ Zariski.functions (Module.End ℂ V), f T = 1 ∧ ∀ U : Module.End ℂ V, IsNilpotent U → r
      < finrank ℂ (ker (Neutral.difference U U)) → f U = 0 := by
  obtain ⟨f, hf, hTf, hcert⟩ :=
    Zariski.certificate (T := T) (S := T) ht (fun _ => le_rfl)
  refine ⟨f, hf, hTf, ?_⟩
  intro U hU hru
  by_contra hne
  have hTU : ∀ i, powerRank T i ≤ powerRank U i := hcert U hne
  have hdim : finrank ℂ (ker (Neutral.difference U U)) ≤
      finrank ℂ (ker (Neutral.difference T T)) :=
    chain_centralizer_order (T := U) (U := T) hU hTU
  exact (not_lt_of_ge hr) (lt_of_lt_of_le hru hdim)

end BMSZ.Counting.Analytic
