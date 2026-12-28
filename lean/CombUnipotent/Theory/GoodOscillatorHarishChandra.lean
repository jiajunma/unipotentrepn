import CombUnipotent.Theory.GoodOscillatorTranspose

/-! # Central transpose derived from ordinary Harish-Chandra coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.RootDensity
attribute [local instance 2000] LieRing.ofAssociativeRing
variable {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B]
  {D : Directions S.G B} (v : Realization S D)

namespace Realization

theorem opposite {n : ℕ} {T : Triangle v.tangent n}
    {l : List ℂ} (F : T.Evaluations l) (x : B) :
    F.forward (v.antipode.op x) = F.backward x := by
  let f : Module.Dual ℂ B := F.forward.comp v.antipode.op - F.backward
  refine sub_eq_zero.mp (T.vanishing (fun _ hx _ hy ↦ v.tangent_bracket hx hy)
    v.tangent_generates f ?_ ?_ ?_ ?_ x)
  · change F.forward (v.antipode.op 1) - F.backward 1 = 0
    rw [v.antipode.one,F.first,F.second,sub_self]
  · intro p y
    change F.forward (v.antipode.op (p.val*y)) - F.backward (p.val*y) = 0
    rw [v.antipode.product,v.skew_tangent (T.pos p.prop),mul_neg,map_neg,F.pos,
      F.opposite_pos,neg_zero,sub_self]
  · intro m y
    change F.forward (v.antipode.op (y*m.val)) - F.backward (y*m.val) = 0
    rw [v.antipode.product,v.skew_tangent (T.neg m.prop),neg_mul,map_neg,F.neg,
      F.opposite_neg,neg_zero,sub_self]
  intro t y hy
  change F.forward (v.antipode.op y) - F.backward y = 0 at hy
  change F.forward (v.antipode.op (t.val*y)) - F.backward (t.val*y) = 0
  rw [v.antipode.product,v.skew_tangent (T.diag t.prop),mul_neg,map_neg,F.shift,
    F.opposite_shift,T.weight_neg,sub_eq_zero.mp hy]
  ring

/-- The two Harish-Chandra evaluations use opposite choices of positive
roots. The input contains no compatibility with any antiautomorphism. -/
structure HarishChandra {Z : Type} (C : Center S.sig Z B) extends v.FullCenter C where
  roots : Triangle v.tangent (S.sig.dim / 2)
  evaluations : ∀ l : List ℂ, l.length = S.sig.dim / 2 → ∃ F : roots.Evaluations l,
    (∀ z, F.forward (C.incl z) = C.eval l z) ∧
    (∀ z, F.backward (C.incl z) = C.eval (l.map Neg.neg) z)

variable {v} {Z : Type} {C : Center S.sig Z B}

theorem HarishChandra.transpose (H : v.HarishChandra C) : C.Transpose v.antipode := by
  intro z
  obtain ⟨z',he⟩ := v.stable H.toFullCenter z
  refine ⟨z',he,fun l hl ↦ ?_⟩
  obtain ⟨F,hf,hb⟩ := H.evaluations l hl
  rw [← hf,← he,v.opposite F,hb]

theorem HarishChandra.fixed (H : v.HarishChandra C) (P : Antipode D) (z : Z) :
    P.op (C.incl z) = C.incl z := by
  rw [op_unique P v.antipode]
  exact H.transpose.fixed z

end Realization

end BMSZ.Theory.GoodOscillator
