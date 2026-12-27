import CombUnipotent.Cartans.RealParameterComponent

/-! # Integral reflections and the unique extra test for coherent continuation -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit Symbols Cartans CartanSp Roots
variable {xs : DualPart} {s : Analysis.Kind} {G : Type} [Group G]
  {T : OrbitTable G} {D : G ≃* integralPair xs s} (E : Coordinates T D)

def extra (v : T.ambient) : Prop :=
  doubled s (AxisB xs s) (AxisG xs s) ∧ E.read v = outside s _ _

theorem extra_exists (hd : doubled s (AxisB xs s) (AxisG xs s)) :
    ∃! v, extra E v := by
  obtain ⟨v,hv⟩ := (E.range _).mpr (outside_allowed hd)
  exact ⟨v,⟨hd,hv⟩,fun _ hu ↦ E.inj (hu.2.trans hv.symm)⟩

theorem extra_involution {v : T.ambient} (h : extra E v) : v*v = 1 := by
  apply E.inj
  rw [map_mul, h.2, outside_square, map_one]

theorem extra_nonintegral {v : T.ambient} (h : extra E v) : v ∉ T.incl.range := by
  rw [in_range_iff E, h.2, outside_negative h.1]
  norm_num

theorem extra_coset {v : T.ambient} (h : extra E v) (u : T.ambient) :
    u ∉ T.incl.range ↔ u * v ∈ T.incl.range := by
  rw [in_range_iff E, in_range_iff E, map_mul, h.2, map_mul, outside_negative h.1]
  rcases mul_self_eq_one_iff.mp (obstruct_sq s (E.read u)) with hu|hu <;> norm_num [hu]

include E in
theorem proper_iff :
    T.incl.range ≠ ⊤ ↔ doubled s (AxisB xs s) (AxisG xs s) := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply top_unique
    intro u _
    exact Classical.byContradiction fun hu ↦ hn (doubled_of_outside E u hu)
  · intro hd he
    obtain ⟨v,hv,_⟩ := extra_exists E hd
    exact extra_nonintegral E hv (he ▸ Subgroup.mem_top v)

include E in
theorem integral_index :
    T.incl.range.index = if doubled s (AxisB xs s) (AxisG xs s) then 2 else 1 := by
  split
  · next hd =>
    obtain ⟨v,hv,_⟩ := extra_exists E hd
    apply Subgroup.index_eq_two_iff.mpr
    refine ⟨v,fun u ↦ ?_⟩
    rw [← extra_coset E hv u]
    by_cases h : u ∈ T.incl.range <;> simp [Xor, h]
  · next hd =>
    exact Subgroup.index_eq_one.mpr (not_not.mp (mt (proper_iff E).mp hd))

def steps : Set T.ambient := rootSteps E ∪ {v | extra E v}

theorem steps_generate : Subgroup.closure (steps E) = ⊤ := by
  let H := Subgroup.closure (steps E)
  have h : T.incl.range ≤ H := by
    rw [← roots_generate E]
    exact Subgroup.closure_mono (Set.subset_union_left)
  apply top_unique
  intro u _
  by_cases hu : u ∈ T.incl.range
  · exact h hu
  obtain ⟨v,hv,_⟩ := extra_exists E (doubled_of_outside E u hu)
  exact (H.mul_mem_cancel_right (Subgroup.subset_closure (Or.inr hv))).mp
    (h ((extra_coset E hv u).mp hu))

end BMSZ.Counting.RealTorus.Coherent.Signed
