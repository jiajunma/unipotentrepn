import CombUnipotent.Howe.CenterEmbedding

/-!
# The spectral theorem on the specified Schrödinger actions

Weak derivatives along the given real curves determine each map out
of the enveloping algebra. Thus it suffices to verify the action of a
faithful polynomial model on these curves. No topology on the
algebraic coefficient itself is required.
-/

noncomputable section
namespace BMSZ.Howe.CenterTransfer
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.RootDensity Theory Theory.GoodOscillator
open scoped Classical


open Analysis.Symplectic Analysis.Heisenberg
attribute [local instance] Two.model_poly

variable {S A : Stage} {x : ℕ} {X : Smooth A} {a : Theta S X x}
  {v : Realization S.toClassicalGroup S.dirs}
  {v' : Realization A.toClassicalGroup A.dirs}
  {H : v.HarishChandra S.center} {H' : v'.HarishChandra A.center}
  {R : Type} [Ring R] [Algebra ℂ R]
  {w : S.R →ₐ[ℂ] R} {w' : A.R →ₐ[ℂ] R}

theorem Tests.realization (r : RowFrame a) (e : R →ₐ[ℂ] Module.End ℂ (Model a.l))
    (he : Function.Injective e) (l : Compatible S.dirs (target a.Ω).act (e.comp w))
    (s : Compatible A.dirs (rightAction a.Ω) (e.comp w')) (t : Tests H H' w w') :
    Tests H H' r.w r.w' := by
  have := Moment.separating (X := Model a.l)
  rw [← l.unique r.left,← s.unique r.right]
  exact t.push e he

theorem Lifts.realization (r : RowFrame a) (e : R →ₐ[ℂ] Module.End ℂ (Model a.l))
    (l : Compatible S.dirs (target a.Ω).act (e.comp w))
    (s : Compatible A.dirs (rightAction a.Ω) (e.comp w'))
    (q : Lifts S.center A.center w w') : Lifts S.center A.center r.w r.w' := by
  have := Moment.separating (X := Model a.l)
  rw [← l.unique r.left,← s.unique r.right]
  exact q.map e

theorem Tests.real_transfer (r : RowFrame a) (e : R →ₐ[ℂ] Module.End ℂ (Model a.l))
    (he : Function.Injective e) (l : Compatible S.dirs (target a.Ω).act (e.comp w))
    (s : Compatible A.dirs (rightAction a.Ω) (e.comp w')) (t : Tests H H' w w')
    (q : Lifts S.center A.center w w') :
    r.Transfer ∧ ∀ (z : S.Z) (z' : A.Z),
      r.w (S.center.incl z) = r.w' (r.op.op (A.center.incl z')) ↔
        Substitution S.center A.center z z' := by
  have u := Tests.realization r e he l s t
  have b := Lifts.realization r e l s q
  exact ⟨Tests.row (r := r) u b,Tests.matched (r := r) u b⟩

end BMSZ.Howe.CenterTransfer
