import CombUnipotent.CountingProof.UnitaryCoordinates

/-! # The determinant cover of a sum of unitary spaces

Use the same determinant sheets as the unitary oscillator construction.
The formula with ordinary target forgets the phase of a covered first block.
The formula with covered target multiplies the two phases.
-/

noncomputable section

namespace BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix

variable {b g : GroupLabel}
variable {cv : Bool} {p : Signs}

theorem plain_injective (h : g.1 = false) : Function.Injective (projection g) := by
  intro x y e
  have hx := phase_eq x
  have hy := phase_eq y
  simp [Phase, h] at hx hy
  exact group_ext e (hx.trans hy.symm)

/-- The central sign is defined also for the empty signature. -/
def signFlip (p : Signs) : group (true, p) :=
  ⟨(1, -1), by intro v w; simp, by simp [Phase]⟩

theorem flip_matrix (p : Signs) : projection (true, p) (signFlip p) = 1 := rfl

theorem flip_phase (p : Signs) : scalar (true, p) (signFlip p) = -1 := rfl

theorem flip_ne (p : Signs) : signFlip p ≠ 1 := by
  intro h
  have := flip_phase p
  rw [h, map_one] at this
  norm_num at this

theorem flip_central (x : group (true, p)) : signFlip p * x = x * signFlip p := by
  apply group_ext
  · simp only [map_mul, flip_matrix, one_mul, mul_one]
  · rw [map_mul, map_mul, mul_comm]

theorem sheet_iff (x y : group (true, p)) :
    projection (true, p) x = projection (true, p) y ↔ x = y ∨ x = signFlip p * y := by
  constructor
  · intro h
    have hx : scalar (true, p) x ^ 2 = (projection (true, p) x).det := phase_eq x
    have hy : scalar (true, p) y ^ 2 = (projection (true, p) y).det := phase_eq y
    rw [h, ← hy, sq_eq_sq_iff_eq_or_eq_neg] at hx
    rcases hx with e | e
    · exact Or.inl (group_ext h e)
    · right
      apply group_ext
      · rw [map_mul, flip_matrix, one_mul, h]
      · rw [map_mul, flip_phase, neg_one_mul, e]
  · rintro (rfl | rfl)
    · rfl
    · rw [map_mul, flip_matrix, one_mul]

def joinMatrix (cv : Bool) (x : group b × group g) : Sq (ambient cv b g) :=
  diagonal cv (projection b x.1) (projection g x.2)

theorem join_one : joinMatrix cv (1 : group b × group g) = 1 := by
  rw [joinMatrix, Prod.fst_one, Prod.snd_one, map_one, map_one, diagonal_one]

theorem join_mul (x y : group b × group g) :
    joinMatrix cv (x * y) = joinMatrix cv x * joinMatrix cv y := by
  simp only [joinMatrix, Prod.fst_mul, Prod.snd_mul, map_mul, diagonal_mul]

def merge (cv : Bool) (h : cv = true → b.1 = true ∧ g.1 = true) :
    group b × group g →* group (ambient cv b g) where
  toFun x := ⟨(⟨joinMatrix cv x, joinMatrix cv x⁻¹,
    by rw [← join_mul, mul_inv_cancel, join_one],
    by rw [← join_mul, inv_mul_cancel, join_one]⟩,
    if cv then x.1.val.2 * x.2.val.2 else 1),
    diagonal_preserves (form_preserved x.1) (form_preserved x.2), by
      cases cv
      · rfl
      · obtain ⟨hb, hg⟩ := h rfl
        have hx := phase_eq x.1
        have hy := phase_eq x.2
        simp [Phase, hb, hg] at hx hy
        change (scalar b x.1 * scalar g x.2) ^ 2 = (joinMatrix true x).det
        rw [mul_pow, hx, hy, joinMatrix, diagonal_det]⟩
  map_one' := group_ext join_one (by
    cases cv
    · rfl
    · exact one_mul (1 : ℂ))
  map_mul' x y := group_ext (join_mul x y) (by
    cases cv
    · exact (one_mul (1 : ℂ)).symm
    · exact mul_mul_mul_comm (scalar b x.1) (scalar b y.1) (scalar g x.2) (scalar g y.2))

theorem merge_matrix (h : cv = true → b.1 = true ∧ g.1 = true) (x : group b × group g) :
    projection _ (merge cv h x) = diagonal cv (projection b x.1) (projection g x.2) := rfl

theorem merge_phase (h : cv = true → b.1 = true ∧ g.1 = true) (x : group b × group g) :
    scalar _ (merge cv h x) = if cv then scalar b x.1 * scalar g x.2 else 1 := by
  cases cv <;> rfl

end BMSZ.Counting.Standard.UnitaryBlocks
