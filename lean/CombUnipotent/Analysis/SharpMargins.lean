import CombUnipotent.Analysis.SharpObstruction

/-! # The three strict inequalities, including compact factors -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

variable {a b D E : ℝ} {S T : Signature}

/-- Omit a margin exactly when the corresponding axis is absent. -/
structure Margins (S T : Signature) (a b D E : ℝ) : Prop where
  source : 0 < T.rank → 0 < D
  middle : 0 < S.rank → 0 < E
  diagonal : 0 < S.rank → 0 < T.rank → b < a * (D+E)

theorem necessary_strip {ε : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hε : 0 < ε)
    (h : Narrow S T a b D E ε) :
    Margins S T a b D E := by
  constructor
  · intro ht
    have h' := strict_axes hε h hb (c := 0) (d := 1) le_rfl zero_le_one (Or.inr zero_lt_one)
      (fun _ ↦ rfl) (fun h ↦ (ht.ne' h).elim)
    norm_num at h'
    exact pos_of_mul_pos_right h' ha.le
  · intro hs
    have h' := strict_axes hε h hb (c := 1) (d := 0) zero_le_one le_rfl (Or.inl zero_lt_one)
      (fun h ↦ (hs.ne' h).elim) (fun _ ↦ rfl)
    norm_num at h'
    exact pos_of_mul_pos_right h' ha.le
  · intro hs ht
    have h' := strict_axes hε h hb (c := 1) (d := 1) zero_le_one zero_le_one (Or.inl zero_lt_one)
      (fun h ↦ (hs.ne' h).elim) (fun h ↦ (ht.ne' h).elim)
    simpa [mul_add,add_comm] using h'

theorem necessary (ha : 0 < a) (hb : 0 ≤ b) (h : Finite S T a b D E) :
    Margins S T a b D E := necessary_strip ha hb zero_lt_one (h.narrow 1)

/-- The value of an absent rate does not affect the kernel. -/
def active (n : ℕ) (b d : ℝ) := if n = 0 then b + 1 else d

theorem active_mass {n : ℕ} (x : Coord n) (b d : ℝ) :
    active n b d * mass x = d * mass x := by
  cases n <;> simp [active,mass]

theorem active_pos {n : ℕ} {d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < n → 0 < d) :
    0 < active n b (a*d) := by
  unfold active
  split
  · positivity
  · rename_i hn
    exact mul_pos ha (hd (Nat.pos_of_ne_zero hn))

theorem Margins.rates (h : Margins S T a b D E) (ha : 0 < a) (hb : 0 ≤ b) :
    0 < active T.rank b (a*D) ∧ 0 < active S.rank b (a*E) ∧
    b < active T.rank b (a*D) + active S.rank b (a*E) := by
  have h₁ := active_pos ha hb h.source
  have h₂ := active_pos ha hb h.middle
  refine ⟨h₁,h₂,?_⟩
  by_cases ht : T.rank = 0
  · rw [active,ite_eq_left ht]
    linarith
  by_cases hs : S.rank = 0
  · rw [show active S.rank b (a*E) = b+1 by simp [active,hs]]
    linarith
  rw [active,active,ite_eq_right ht,ite_eq_right hs,← mul_add]
  exact h.diagonal (Nat.pos_of_ne_zero hs) (Nat.pos_of_ne_zero ht)

end BMSZ.Analysis.Sharp
