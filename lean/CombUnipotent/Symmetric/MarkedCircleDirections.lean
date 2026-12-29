import CombUnipotent.Symmetric.MarkedCircleCover
import CombUnipotent.Symmetric.MarkedRoots

/-! # One-parameter subgroups of the maximal compact tori -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Det
open scoped ComplexConjugate

variable {n : ℕ} {x : Marked n} {u : Bool}

theorem ray_mem_circle (v : x.motions u) :
    ray v ∈ x.circleGroup u ↔ ∀ i, (v.val i).re = 0 := by
  simp only [mem_circleGroup, values_ray, Complex.norm_exp, Real.exp_eq_one_iff]

theorem compact_directions (v : x.motions u) :
    (∀ t : ℝ, ray (t • v) ∈ x.circleGroup u) ↔ ∀ i, (v.val i).re = 0 := by
  constructor
  · intro h
    exact (ray_mem_circle v).mp (by simpa using h 1)
  · intro h t
    rw [ray_mem_circle]
    intro i
    change (t • v.val i).re = 0
    simp [Algebra.smul_def, h i]

theorem compact_lifts (v : x.motions true) :
    (∀ t : ℝ, up (t • v) ∈ x.circleCover) ↔ ∀ i, (v.val i).re = 0 :=
  compact_directions v

def circleDirections (x : Marked n) (u : Bool) : Set (Fin n → ℂ) :=
  {z | ∃ v : x.motions u, v.val = z ∧ ∀ t : ℝ, ray (t • v) ∈ x.circleGroup u}

def liftDirections (x : Marked n) : Set (Fin n → ℂ) :=
  {z | ∃ v : x.motions true, v.val = z ∧ ∀ t : ℝ, up (t • v) ∈ x.circleCover}

theorem liftDirections_eq (x : Marked n) : x.liftDirections = x.circleDirections true := rfl

theorem mem_circleDirections (z : Fin n → ℂ) :
    z ∈ x.circleDirections u ↔ z ∈ x.motions u ∧ ∀ i, (z i).re = 0 := by
  constructor
  · rintro ⟨v, rfl, h⟩
    exact ⟨v.property, (compact_directions v).mp h⟩
  · rintro ⟨hv, h⟩
    exact ⟨⟨z, hv⟩, rfl, (compact_directions _).mpr h⟩

theorem circleDirections_iff (z : Fin n → ℂ) :
    z ∈ x.circleDirections u ↔ z ∈ x.compactPart u ∧ ∀ i, (z i).re = 0 := by
  rw [mem_circleDirections, mem_compactPart]
  have conj_eq (h : ∀ i, (z i).re = 0) (i : Fin n) : conj (z i) = -z i := by
    apply Complex.ext <;> simp [h i]
  change ((∀ i, z (x.partner i) = if u then -conj (z i) else conj (z i)) ∧ _) ↔ _
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨fun i ↦ by simpa only [conj_eq h i, neg_neg] using hv i, h⟩
  · rintro ⟨hv, h⟩
    exact ⟨fun i ↦ by simpa only [conj_eq h i, neg_neg] using hv i, h⟩

end BMSZ.Counting.Symmetric.Marked
