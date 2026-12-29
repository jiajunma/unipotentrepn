import CombUnipotent.Symmetric.MarkedInvolution

/-!
# Imaginary roots for the type A compact Cartan directions

The compact directions on a conjugate pair of eigenlines are opposite in
linear groups and equal in unitary groups. A single direction is split
in real GL and compact in a unitary group. We test a coroot against the
resulting complex subspace, before imposing either marking.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv
open scoped Classical

variable {n : ℕ} (x : Marked n) (u : Bool) {i j : Fin n}

def compactPart : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ k, v (x.partner k) = if u then v k else -v k}
  zero_mem' := by intro k; simp
  add_mem' := by
    intro v w hv hw k
    simp only [Pi.add_apply, hv k, hw k]
    split <;> simp [add_comm]
  smul_mem' := by
    intro a v hv k
    simp only [Pi.smul_apply, hv k]
    split <;> simp

theorem mem_compactPart (v : Fin n → ℂ) :
    v ∈ x.compactPart u ↔ ∀ k, v (x.partner k) = if u then v k else -v k := Iff.rfl

def axis (i k : Fin n) : ℂ := if k = i then 1 else 0

def coroot (i j : Fin n) : Fin n → ℂ := axis i - axis j

def imaginary (i j : Fin n) : Prop := i ≠ j ∧ coroot i j ∈ x.compactPart u

theorem partner_eq (i j : Fin n) : x.partner i = j ↔ i = x.partner j :=
  ⟨fun h ↦ by rw [← h, x.twice], fun h ↦ by rw [h, x.twice]⟩

theorem axis_partner (i k : Fin n) : axis i (x.partner k) = axis (x.partner i) k := by
  simp only [axis, x.partner_eq k i]

theorem axis_mem (i : Fin n) : axis i ∈ x.compactPart true ↔ x.partner i = i := by
  rw [mem_compactPart]
  constructor
  · intro h
    by_contra hi
    simpa [axis, hi] using h i
  · intro hi k
    simp [x.axis_partner, hi]

theorem coroot_one (h : i ≠ j) (k : Fin n) : coroot i j k = 1 ↔ k = i := by
  by_cases hi : k = i
  · simp [coroot, axis, hi, h]
  by_cases hj : k = j <;> norm_num [coroot, axis, hi, hj, h.symm]

theorem coroot_neg (h : i ≠ j) (k : Fin n) : coroot i j k = -1 ↔ k = j := by
  have he : coroot i j k = -coroot j i k := (neg_sub _ _).symm
  rw [he, neg_inj, coroot_one h.symm]

theorem linear_iff (i j : Fin n) :
    x.imaginary false i j ↔ i ≠ j ∧ x.partner i = j := by
  refine and_congr_right fun h ↦ ?_
  rw [mem_compactPart]
  constructor
  · intro hv
    apply (coroot_neg h _).mp
    rw [hv, (coroot_one h i).mpr rfl]
    rfl
  · intro hi k
    have hj := (x.partner_eq i j).mp hi
    simp [coroot, x.axis_partner, hi, ← hj]

theorem unitary_iff (i j : Fin n) :
    x.imaginary true i j ↔ i ≠ j ∧ x.partner i = i ∧ x.partner j = j := by
  refine and_congr_right fun h ↦ ?_
  constructor
  · intro hv
    rw [mem_compactPart] at hv
    refine ⟨(coroot_one h _).mp ?_, (coroot_neg h _).mp ?_⟩
    · exact (hv i).trans ((coroot_one h i).mpr rfl)
    · exact (hv j).trans ((coroot_neg h j).mpr rfl)
  · rintro ⟨hi, hj⟩
    exact (x.compactPart true).sub_mem ((x.axis_mem i).mpr hi) ((x.axis_mem j).mpr hj)

end BMSZ.Counting.Symmetric.Marked
