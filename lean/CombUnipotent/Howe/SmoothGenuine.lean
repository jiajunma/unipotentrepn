import CombUnipotent.Howe.SmoothRows

/-!
# The covering character of the full and recursive lifts

At a metaplectic target, the other member is odd orthogonal. The
oscillator therefore acts by the genuine character on the target
kernel. This descends even if the quotient is zero.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots

theorem full_genuine {S A : ClassicalGroup} (Q : SchrödingerPair S A)
    (X : Action A.G) [PolynormableSpace ℂ X.V] :
    Genuine S.native.defining (operators (Q.fullObject (operators X))) := by
  have h := genuine_full Q.model Q.normalized Q.dual (operators X)
    (UnitaryCharacter.trivial S.G) (fun _ ↦ rfl)
  intro hm g hg hn x
  exact (one_smul ℂ (operators (Q.fullObject (operators X)) g x)).symm.trans (h hm g hg hn x)

variable (P : Choices) {s : Kind} {z w : Signs} {a : Index}

theorem lift_genuine (h : dual s z w) (ha : a ∈ (tower P).cw s.dual w) :
    Genuine (groupAt s z).native.defining (operators (output P s z w a)) := by
  let X := (tower P).rep s.dual w a
  have c := member P a ha
  have : PolynormableSpace ℂ X.V := c.1.poly
  let m : Action.Match X X := matchOfEquiv (ContinuousLinearEquiv.refl ℂ _) (fun _ _ ↦ rfl)
  obtain ⟨_,e,_,_,he⟩ := lift_comparison P h ha (P h) m
  let i : Action.Match ((P h).fullObject (operators X)) (output P s z w a) := matchOfEquiv e he
  exact genuine_match i (full_genuine (P h) X)

variable {xs : DualPart} {x : ℕ}

theorem row_genuine (p : Paint xs) :
    Genuine (groupAt p.kind p.sign).native.defining
      (operators ((tower P).rep p.kind p.sign (row P p))) := by
  cases xs with
  | nil => exact seed_genuine P p
  | cons x xs =>
    rw [step]
    exact op_genuine P _ _ (closed P (row_pair p) (input_member P p))
      (lift_genuine P (row_pair p) (input_member P p))

theorem input_genuine (p : Paint (x :: xs)) :
    Genuine (groupAt p.kind.dual p.tail.sign).native.defining
      (operators ((tower P).rep p.kind.dual p.tail.sign
        ((op P p.kind.dual p.tail.sign false (RowCharacters.bit p.before)).perm
          (row P p.tail)))) := by
  rw [← p.dual]
  exact op_genuine P _ _ (row_member P p.tail) (row_genuine P p.tail)

end BMSZ.Howe.SmoothTower
