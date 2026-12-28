import CombUnipotent.Theory.GoodOscillatorHarishChandra

/-! # Canonical infinitesimal actions on the first oscillator in each row -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.OpenCell.Compact
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.Moment Analysis.Polar.Lie
open scoped Matrix.Norms.Operator
open Analysis.SectionTen GoodDifferential

attribute [local instance] Two.model_poly
variable {S A : Stage} (f : First S.toClassicalGroup A.toClassicalGroup)
    (hd : A.sig.kind = S.sig.kind.dual)

theorem separates (l : ℕ) : SeparatingDual ℂ (Model l) := by
  constructor
  intro u hu
  by_contra! h
  apply hu
  apply pairing_eq
  intro v
  rw [← pairCLM_apply,← pairCLM_apply,h,map_zero]

attribute [local instance] separates

include hd in
theorem left_weak : WeakAction (S := S.toClassicalGroup) (Analysis.Symplectic.target f.Ω).act where
  orbit u := (f.Ω.strong u).comp (continuous_id.prodMk continuous_const)
  along _ h := target_generator f hd h

include hd in
theorem right_weak : WeakAction (S := A.toClassicalGroup) (rightAction f.Ω) where
  orbit u := (f.Ω.strong u).comp (continuous_const.prodMk continuous_id)
  along _ h := source_generator f hd h

abbrev ModelAt (S : Stage) := Realization S.toClassicalGroup S.dirs

variable (s : ModelAt S) (u : ModelAt A) (hc : u.HarishChandra A.center)

def action : OscillatorAction S A f where
  target := s.action (left_weak f hd)
  source := u.action (right_weak f hd)
  left := s.compatible (left_weak f hd) S.add
  right := u.compatible (right_weak f hd) A.add
  op := u.antipode
  transpose := hc.transpose

theorem action_unique (p q : OscillatorAction S A f) : p = q := by
  have hl := p.left.unique q.left
  have hr := p.right.unique q.right
  have ht := op_unique p.op q.op
  cases p
  cases q
  cases hl
  cases hr
  cases ht
  rfl

def orbitFrame : OrbitFrame S := ⟨s.cover.finite⟩

theorem tests_unique (p q : OrbitFrame S) : p = q := by
  cases p
  cases q
  rfl

end BMSZ.Theory.GoodOscillator
