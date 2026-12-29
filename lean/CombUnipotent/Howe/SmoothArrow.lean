import CombUnipotent.Howe.SmoothGenuine

/-!
# The two exponents at a nonempty row

The determinant is evaluated on the source. The negative-block
character is evaluated on the target. At a quaternionic row both
characters are trivial.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
variable (P : Choices) {xs : DualPart} {x : ℕ}

variable (p : Paint (x :: xs))

abbrev TargetGroup := groupAt p.kind p.sign
abbrev SourceGroup := groupAt p.kind.dual p.tail.sign

def pre : UnitaryCharacter (SourceGroup p).G :=
  opChar (cover p.kind.dual p.tail.sign) false (bit p.before)

def post : UnitaryCharacter (TargetGroup p).G :=
  opChar (cover p.kind p.sign) true (bit p.after)

theorem pre_off (h : p.before = false) : pre p = UnitaryCharacter.trivial _ := by
  rw [pre,h]
  rfl

theorem pre_on (h : p.before = true) :
    orthogonal (SourceGroup p) ∧ pre p = determinant (SourceGroup p) := by
  constructor
  · have e := before_orth p h
    rw [p.dual] at e
    rw [orthogonal,SourceGroup,group_signature (row_pair p).2]
    exact e
  rw [pre,h]
  rfl

theorem post_off (h : p.after = false) : post p = UnitaryCharacter.trivial _ := by
  rw [post,h]
  rfl

theorem post_on (h : p.after = true) :
    orthogonal (TargetGroup p) ∧
    (∀ g, (post p).val g * (post p).val g = 1) ∧
    ∀ k : (TargetGroup p).native.K, (post p).val k = negativeDet (TargetGroup p) k := by
  have e : orthogonal (TargetGroup p) := by
    rw [orthogonal,TargetGroup,painted_signature]
    exact after_orth p h
  rw [post,h]
  exact ⟨e,negativeSign_square (cover p.kind p.sign),negativeSign_compact (cover p.kind p.sign) e⟩

theorem quaternionic_off (h : p.kind = .Cstar ∨ p.kind = .Dstar) :
    pre p = UnitaryCharacter.trivial _ ∧ post p = UnitaryCharacter.trivial _ := by
  constructor
  · apply pre_off
    by_contra! he
    have e := before_orth p (Bool.eq_true_of_not_eq_false he)
    rw [p.dual] at e
    rcases h with h|h <;> simp [h,Kind.dual] at e
  apply post_off
  by_contra! he
  have e := after_orth p (Bool.eq_true_of_not_eq_false he)
  rcases h with h|h <;> simp [h] at e

theorem stage_before {A : Stage} {Y : Smooth A} {B : Stage} {t : Theta B Y x}
    (c : t.Characters p) (d : A.toClassicalGroup.CoverData) :
    t.before = opChar d false (bit p.before) := by
  cases h : p.before with
  | false => exact c.before_one h
  | true => exact char_ext (c.before_det h)

theorem stage_after {A : Stage} {Y : Smooth A} {B : Stage} {t : Theta B Y x}
    (c : t.Characters p) (a : p.Realizes B) (d : B.toClassicalGroup.CoverData) :
    t.after = opChar d true (bit p.after) := by
  cases h : p.after with
  | false => exact c.after_one h
  | true =>
    have u : OrthogonalSign B := by rw [OrthogonalSign,a.kind]; exact after_orth p h
    exact negative_stage d u _ t.after_sq (c.after_det h)

end BMSZ.Howe.SmoothTower
