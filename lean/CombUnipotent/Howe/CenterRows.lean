import CombUnipotent.Howe.CenterSpectral
import CombUnipotent.Theory.LocalRows

/-!
# Construction of Przebinda transfer and the source transpose

The two differentiated actions on a row are compared before taking
the oscillator quotient. The formula with the transpose uses the
principal antiautomorphism attached to the actual source directions.
-/

noncomputable section
namespace BMSZ.Howe.CenterTransfer
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.RootDensity Theory Theory.GoodOscillator
open scoped Classical

section
variable {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B]
  {D : Directions S.G B} {v : Realization S D}
  {Z : Type} {C : Center S.sig Z B}
variable {A : ClassicalGroup} {B' : Type} [Ring B'] [Algebra ℂ B']
  {D' : Directions A.G B'} {v' : Realization A D'}
  {Z' : Type} {C' : Center A.sig Z' B'}
  {R : Type} [Ring R] [Algebra ℂ R]
  {w : B →ₐ[ℂ] R} {w' : B' →ₐ[ℂ] R}
variable {H : v.HarishChandra C} {H' : v'.HarishChandra C'}
  {W : Type} [AddCommGroup W] [Module ℂ W]
  {p : B →ₐ[ℂ] Module.End ℂ W} {p' : B' →ₐ[ℂ] Module.End ℂ W}

/-- The rank hypothesis is supplied by deletion on the painted rows. -/
def Tests.transfer (t : Tests H H' p p') (hr : A.sig.dim/2 ≤ S.sig.dim/2)
    (q : Lifts C C' p p') : Przebinda C C' p p' where
  transfer z := (q z).choose
  image _ z := (q z).choose_spec
  spectral _ l hl z := t.spectral hr (q z).choose_spec l hl

theorem Tests.onto (t : Tests H H' p p') (hr : A.sig.dim/2 ≤ S.sig.dim/2)
    (q : Lifts C C' p p') (q' : Lifts C' C p' p) (z' : Z') :
    ∃ z, C'.incl ((t.transfer hr q).transfer z) = C'.incl z' :=
  let ⟨z,h,_⟩ := t.surjective hr q' _ ((t.transfer hr q).image hr) z'
  ⟨z,h⟩

theorem Tests.neutral (t : Tests H H' p p')
    {x : ℕ} {xs : DualPart} (d : Neutral.Delete S.sig A.sig x xs)
    (q : Lifts C C' p p') (z : Z) :
    C'.character xs ((t.transfer d.rank q).transfer z) = C.character (x :: xs) z :=
  (t.transfer d.rank q).character d z

end

variable {S A : Stage} {x : ℕ} {X : Smooth A} {a : Theta S X x}
  {v : Realization S.toClassicalGroup S.dirs}
  {v' : Realization A.toClassicalGroup A.dirs}
  {H : v.HarishChandra S.center} {H' : v'.HarishChandra A.center}
  {r : RowFrame a}

theorem Tests.row (t : Tests H H' r.w r.w') (q : Lifts S.center A.center r.w r.w') :
    r.Transfer := ⟨t.transfer a.descent.delete.rank q⟩

theorem Tests.matched (t : Tests H H' r.w r.w') (q : Lifts S.center A.center r.w r.w')
    (z : S.Z) (z' : A.Z) :
    r.w (S.center.incl z) = r.w' (r.op.op (A.center.incl z')) ↔
      Substitution S.center A.center z z' := by
  rw [H'.fixed r.op z']
  exact t.lift_iff a.descent.delete.rank q z z'

theorem Tests.row_character (t : Tests H H' r.w r.w') (q : Lifts S.center A.center r.w r.w')
    (z : S.Z) :
    ∃! y : A.R, ∃ z' : A.Z, A.center.incl z' = y ∧ r.w (S.center.incl z) = r.w' (r.op.op y) ∧
      A.center.character A.rows z' = S.center.character S.rows z := by
  let d := a.descent.delete
  let z' := (t.transfer d.rank q).transfer z
  have he : r.w (S.center.incl z) = r.w' (A.center.incl z') :=
    (t.transfer d.rank q).image d.rank z
  refine ⟨A.center.incl z',⟨z',rfl,?_,?_⟩,?_⟩
  · rw [H'.fixed];exact he
  · rw [a.descent.rows];exact t.neutral d q z
  rintro _ ⟨y,rfl,hy,_⟩
  rw [H'.fixed] at hy
  exact t.smaller (hy.symm.trans he)

end BMSZ.Howe.CenterTransfer
