import CombUnipotent.Theory.ScopedGood

/-! # Sources admitted by a row comparison -/

noncomputable section

namespace BMSZ.Theory
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X : Smooth A} {x : ℕ} {xs : DualPart}

/-- The full family of series, or just the history in a fixed scope. -/
inductive LiftDomain where
  | all
  | fixed

/-- At the empty painting the two conditions agree. -/
def LiftDomain.Accepts (u : LiftDomain) (ok : LiftScope) (L : Stages) (p : Paint xs)
    (X : Smooth (L.obj p)) : Prop :=
  match u with
  | .all => Series p X
  | .fixed => L.History ok p X

variable {u : LiftDomain} {ok ok' : LiftScope} {p : Paint xs} {Y : Smooth (L.obj p)}

theorem LiftDomain.Accepts.series (h : u.Accepts ok L p Y) : Series p Y := by
  cases u with
  | all => exact h
  | fixed => exact Stages.History.series (ok := ok) (L := L) h

theorem LiftDomain.Accepts.of_history (h : L.History ok p Y) : u.Accepts ok L p Y := by
  cases u with
  | all => exact h.series
  | fixed => exact h

/-- Restricting the list of previous rows only shrinks the admissible histories. -/
theorem Stages.History.mono (h : L.History ok p Y)
    (f : ∀ {S A : Stage} {x : ℕ} {X : Smooth A} {t : Theta S X x}, ok t → ok' t) :
    L.History ok' p Y := by
  induction xs with
  | nil =>
    rw [Stages.History] at h ⊢
    exact h
  | cons x xs ih =>
    rw [Stages.History] at h ⊢
    obtain ⟨a,B,t,hB,c,d,e⟩ := h
    exact ⟨a,B,t,ih hB,c,fun hd ↦ f (d hd),e⟩

abbrev LiftDomain.Registered (u : LiftDomain) (D : LocalData) (L : Stages)
    (p : Paint xs) (X : Smooth (L.obj p)) : Prop :=
  u.Accepts (fun t ↦ RegisteredRow D t) L p X

end BMSZ.Theory
