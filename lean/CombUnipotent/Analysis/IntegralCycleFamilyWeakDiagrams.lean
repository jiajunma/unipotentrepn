import CombUnipotent.Analysis.IntegralCycleFamilyWeakCharacter

/-! # Both characters and both cycle readings on the actual family -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

open Symplectic.Two StarExact StarExact.IntegralTests

/-- The classical groups, the actual oscillator diagrams and the
irreducibility statement of Lemma 7.9(e). All block embeddings agree
with the ones at the selected index. -/
structure Diagrams (A U R : ClassicalGroup) (s : Kind) (xs : DualPart) (q : Signs)
    (i : Cases s xs) where
  source : (A.sig.p,A.sig.q) = q
  final : (U.sig.p,U.sig.q) = finalSig s xs q
  S : Cases s xs → ClassicalGroup
  kind : ∀ k, (S k).sig.kind = s
  signs : ∀ k, ((S k).sig.p,(S k).sig.q) = k.val.1
  l : Cases s xs → ℕ
  m : Cases s xs → ℕ
  n : Cases s xs → ℕ
  d : ∀ k, ClassicalGroup.Diagram (S k) A U R (l k) (m k) (n k)
  phase : ∀ k, (d k).Phases
  left : ∀ k, (d k).j = (d i).j
  right : ∀ k, (d k).ι = (d i).ι
  cont : Continuous (d i).ι
  simple : ∀ k, Positive.Irreducible (trivialFull (d k).ambient)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i : Cases s xs} (Z : Diagrams A U R s xs q i)

namespace Diagrams

/-- Derive both assignments, both characters and the forgetful comparison
on the last group from the native oscillator data. -/
def family : ClassicalGroup.Family A U R s xs q where
  source := Z.source
  final := Z.final
  D := assignment (Z.phase i).target (doubledOrbit s xs (q.1+q.2))
  W := actual (Z.phase i).target (doubledOrbit s xs (q.1+q.2))
  j := (Z.d i).j
  ι := (Z.d i).ι
  cont := Z.cont
  S := Z.S
  kind := Z.kind
  signs := Z.signs
  C k := lines (Z.phase k).middle xs
  l := Z.l
  m := Z.m
  n := Z.n
  d := Z.d
  phase := Z.phase
  left := Z.left
  right := Z.right
  χ k := unit R k.val.2
  γ k := unit A k.val.2
  twist k g := (restrict_left (Z.d i) k.val.2 g).symm
  simple := Z.simple
  forgets k := by
    have h : (unit R k.val.2).val.comp (Z.d i).ι = choice U k.val.2 :=
      MonoidHom.ext (restrict_right (Z.d i) k.val.2)
    rw [h]
    apply character
    intro hk
    rw [(Z.d i).tgt,Z.kind]
    rcases switched k hk with hk|hk <;> simp [hk,Kind.dual]

theorem tests : AmbientTests Z.family := fun _ _ ↦ rfl

theorem readings : FixedReadings Z.family := ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem visibility :
    Z.family.W.Visible (U.native.paths (Z.phase i).target.finite) U.native.K.subtype
      (doubledOrbit s xs (q.1+q.2)) := visible _ _

end Diagrams
end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
