import CombUnipotent.Theory.GoodParameterKey
import CombUnipotent.Howe.SmoothZero

/-!
# The three initial cases on p. 21

The initial condition is imposed on actual continuous characters.
The three cases determine the character uniquely at the empty
partition. In the negative odd case the signature is exactly (0,1).
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots

variable {S : ClassicalGroup} (d : S.CoverData)
  (hz : S.sig.kind = .M → S.sig.dim = 0)

structure InitialCharacter (χ : UnitaryCharacter S.G) : Prop where
  negative : S.sig.kind = .B → S.sig.p = 0 → ∀ g, χ.val g = fullDet S g
  genuine : S.sig.kind = .M → ∀ g, S.native.defining.data.rep g = 1 → g ≠ 1 → χ.val g = -1
  ordinary : S.sig.kind ≠ .M → (S.sig.kind = .B → S.sig.p ≠ 0) → ∀ g, χ.val g = 1

def origin : UnitaryCharacter S.G :=
  if h : S.sig.kind = .M then (zero_line d (hz h) h).exists.choose
  else if S.sig.kind = .B ∧ S.sig.p = 0 then determinant S
  else UnitaryCharacter.trivial _

theorem origin_correct : InitialCharacter (origin d hz) := by
  constructor
  · intro h hp g
    rw [origin,dite_eq_right (by rw [h]; decide),ite_eq_left ⟨h,hp⟩]
    rfl
  · intro h g _ hg
    rw [origin,dite_eq_left h]
    exact (zero_line d (hz h) h).exists.choose_spec g hg
  · intro h hp g
    rw [origin,dite_eq_right h,ite_eq_right (fun e ↦ hp e.1 e.2)]
    rfl

theorem origin_unique (χ : UnitaryCharacter S.G) (h : InitialCharacter χ) : χ = origin d hz := by
  unfold origin
  split
  next e =>
    exact (zero_line d (hz e) e).unique
      (fun g ↦ h.genuine e g (zero_defining (hz e) g)) (zero_line d (hz e) e).exists.choose_spec
  next e =>
    split
    next b => exact char_ext (h.negative b.1 b.2)
    next b => exact char_ext (h.ordinary e (fun f a ↦ b ⟨f,a⟩))

theorem origin_square (g : S.G) : (origin d hz).val g * (origin d hz).val g = 1 := by
  unfold origin
  split
  next h =>
    by_cases e : g = 1
    · rw [e,map_one,mul_one]
    rw [(zero_line d (hz h) h).exists.choose_spec g e,neg_mul_neg,one_mul]
  next =>
    split
    · exact fullDet_square S g
    exact one_mul _

theorem origin_stage {A : Stage} {X : Smooth A} (L : Line X) :
    InitialCharacter (S := A.toClassicalGroup) L.character ↔ L.Correct :=
  ⟨fun h ↦ ⟨h.negative,h.genuine,h.ordinary⟩,fun h ↦ ⟨h.negative,h.genuine,h.ordinary⟩⟩

variable {xs : DualPart} (p : Paint xs)

theorem painted_signature :
    (groupAt p.kind p.sign).sig =
      ⟨p.kind,p.sign.1,p.sign.2,valid_of_parameter (GoodParameter.parameter p).valid⟩ :=
  group_signature (s := p.kind) (z := p.sign) (valid_of_parameter (GoodParameter.parameter p).valid)

theorem painted_dimension :
    ((groupAt p.kind p.sign).sig.dim : ℝ) = xs.sum + p.kind.shift := by
  rw [painted_signature]
  exact (GoodParameter.parameter p).dimension

variable (b : Paint [])

theorem empty_dimension : (groupAt b.kind b.sign).sig.dim = if b.kind = .B then 1 else 0 := by
  have h := painted_dimension b
  cases e : b.kind <;> simp [e,Kind.shift] at h ⊢ <;> linarith

theorem negative_signature (h : b.kind = .B) (hp : b.sign.1 = 0) : b.sign = (0,1) := by
  have e := empty_dimension b
  rw [painted_signature,ite_eq_left h,Signature.dim] at e
  change b.sign.1 + b.sign.2 = 1 at e
  exact Prod.ext hp (by simpa [hp] using e)

theorem empty_zero : (groupAt b.kind b.sign).sig.kind = .M →
    (groupAt b.kind b.sign).sig.dim = 0 := by
  rw [empty_dimension,painted_signature]
  change b.kind = .M → _
  intro e
  simp [e]

def first := origin (cover b.kind b.sign) (empty_zero b)

end BMSZ.Howe.SmoothTower
