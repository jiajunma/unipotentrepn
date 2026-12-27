import CombUnipotent.Theory.GoodTowerPlan

/-! # Canonical character choices for the doubled real forms -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
variable {S R : Stage} {x : ℕ} {xs : DualPart} {p : Paint (x :: xs)}
  {T : Tower} {C : Charts T} {A : Atlas T}

theorem trivial {G : Type} [Group G] [TopologicalSpace G] [Subsingleton G]
    (χ : UnitaryCharacter G) : χ = UnitaryCharacter.trivial G := by
  obtain ⟨v,h,u⟩ := χ
  have hv : v = 1 := by
    ext g
    rw [Subsingleton.elim g 1,map_one,map_one]
  subst v
  rfl

/-- There is only one character choice at a singleton of dimension zero. -/
theorem small_signs (s : p.Realizes S) {X : Smooth R} (t : Theta S X x)
    (hs : S.linear) (hr : R.linear) (hd : S.sig.dim ≤ 1) : t.Characters p := by
  obtain ⟨hk,hs₀,_,_,hr₀⟩ := t.descent.small hd
  have ks : S.sig.kind ≠ .M := by rcases hk with e|e <;> rw [e] <;> decide
  have kr : R.sig.kind ≠ .M := by
    rw [t.descent.dual]
    rcases hk with e|e <;> rw [e] <;> decide
  have := Stage.trivial hs₀ (hs ks)
  have := Stage.trivial hr₀ (hr kr)
  refine ⟨fun _ ↦ trivial _, fun _ ↦ trivial _, ?_,?_⟩
  · intro _ g
    change t.before.val g = (FinalTwist.determinant R).val g
    rw [Subsingleton.elim g 1,map_one,map_one]
  · intro hy
    have ho := RowCharacters.after_orth p hy
    rw [s.kind] at hk
    rcases hk with e|e <;> simp [e] at ho

namespace Components

/-- Continuity in the actual group charts. No topology on the set of
tower labels or on its abstract groups is required. -/
def ContinuousNeg (d : Components C A) : Prop :=
  ∀ {R : Stage} {s z} (u : Position C R s z), OrthogonalSign R →
    Continuous fun g ↦ d.neg s z (u.group g)

variable (d : Components C A) (c : d.ContinuousNeg)

/-- The same negative-block character selects the analytic twist and
its operation on the smooth category. -/
def last (s : p.Realizes S) (u : Position C S p.kind p.sign) : Last p S := by
  by_cases h : p.after = true
  · have ho : OrthogonalSign S := by
      rw [OrthogonalSign,s.kind]
      exact RowCharacters.after_orth _ h
    let χ : UnitaryCharacter S.G := {
      val := (d.neg _ _).comp u.group.toMonoidHom
      cont := c u ho
      unit g := by
        change ‖d.neg _ _ (u.group g)‖ = 1
        rcases mul_self_eq_one_iff.mp (d.neg_sq _ _ (u.group g)) with e|e <;> simp [e] }
    exact ⟨χ,fun e ↦ False.elim (by simp [h] at e),fun _ ↦ d.pull_neg u ho⟩
  exact ⟨UnitaryCharacter.trivial _, fun _ ↦ rfl, fun e ↦ False.elim (h e)⟩

end Components

end BMSZ.Theory.GoodTower
