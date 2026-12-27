import CombUnipotent.Fock.Operators

/-! # Creation steps on the polynomial coordinates of the common U(1,1) -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

abbrev Powers (I J : Type) := Degrees I × Degrees J
abbrev Site (I J : Type) := (I ⊕ J) × Bool

variable {I J : Type}

def pick (a : Bool) (p : ℕ × ℕ) : ℕ := if a then p.2 else p.1

def degree (w : Powers I J) (i : Site I J) : ℕ :=
  pick i.2 (Sum.elim w.1 w.2 i.1)

theorem degree_ext {w v : Powers I J} (h : ∀ i, degree w i = degree v i) : w = v := by
  apply Prod.ext
  · exact funext fun i ↦ Prod.ext (h (.inl i,false)) (h (.inl i,true))
  · exact funext fun i ↦ Prod.ext (h (.inr i,false)) (h (.inr i,true))

theorem degree_zero (i : Site I J) : degree 0 i = 0 := by
  rcases i with ⟨i,a⟩
  cases i <;> cases a <;> rfl

def modify (a : Bool) (f : ℕ → ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  if a then (v.1, f v.2) else (f v.1,v.2)

variable [DecidableEq I] [DecidableEq J]

def adjust (i : Site I J) (f : ℕ → ℕ) (w : Powers I J) : Powers I J :=
  match i.1 with
  | .inl k => (Function.update w.1 k (modify i.2 f (w.1 k)),w.2)
  | .inr k => (w.1,Function.update w.2 k (modify i.2 f (w.2 k)))

theorem degree_adjust (i j : Site I J) (f : ℕ → ℕ) (w : Powers I J) :
    degree (adjust i f w) j = if i = j then f (degree w j) else degree w j := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  rcases i with i|i <;> rcases j with j|j
  · by_cases h : j = i
    · subst j
      cases a <;> cases b <;> simp [degree,pick,adjust,modify]
    · simp [degree,adjust,h,Ne.symm h]
  · simp [degree,adjust]
  · simp [degree,adjust]
  · by_cases h : j = i
    · subst j
      cases a <;> cases b <;> simp [degree,pick,adjust,modify]
    · simp [degree,adjust,h,Ne.symm h]

theorem adjust_comm {i j : Site I J} (h : i ≠ j) (f g : ℕ → ℕ) (w : Powers I J) :
    adjust i f (adjust j g w) = adjust j g (adjust i f w) := by
  apply degree_ext
  intro k
  by_cases hi : i = k
  · subst k
    simp [degree_adjust,h.symm]
  · simp [degree_adjust,hi]

abbrev inc (i : Site I J) := adjust i Nat.succ
abbrev dec (i : Site I J) := adjust i Nat.pred

theorem dec_inc (i : Site I J) (w : Powers I J) : dec i (inc i w) = w := by
  apply degree_ext
  intro j
  by_cases h : i = j <;> simp [dec,inc,degree_adjust,h]

theorem inc_dec {i : Site I J} {w : Powers I J} (h : degree w i ≠ 0) : inc i (dec i w) = w := by
  apply degree_ext
  intro j
  by_cases he : i = j
  · subst j
    simp [inc,dec,degree_adjust]
    omega
  · simp [inc,dec,degree_adjust,he]

/-- Every monomial is obtained by repeated creation on the vacuum. -/
theorem induction [Fintype I] [Fintype J] {P : Powers I J → Prop}
    (base : P 0) (step : ∀ i w, P w → P (inc i w)) (w : Powers I J) : P w := by
  induction w using WellFounded.induction (measure (fun v : Powers I J ↦ ∑ i, degree v i)).wf with
  | h w ih =>
    by_cases he : w = 0
    · exact he.symm ▸ base
    obtain ⟨i,hi⟩ : ∃ i, degree w i ≠ 0 := by
      by_contra! h
      exact he (degree_ext fun i ↦ (h i).trans (degree_zero _).symm)
    have hl : ∑ j, degree (dec i w) j < ∑ j, degree w j := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases h : i = j <;> simp [dec,degree_adjust,h]
      · exact ⟨i,Finset.mem_univ _,by simp [dec,degree_adjust]; omega⟩
    exact inc_dec hi ▸ step i _ (ih (dec i w) hl)

end BMSZ.UnitaryFock.Covariant
