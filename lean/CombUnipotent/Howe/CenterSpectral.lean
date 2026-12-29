import CombUnipotent.Howe.CenterTests

/-!
# Spectral substitution and unique lifting of operators

Interpolate before choosing an operator lift. Existence of such lifts is
an independent image problem. Uniqueness concerns the included element
because our indexing type for the center may contain repeated labels.
-/

noncomputable section
namespace BMSZ.Howe.CenterTransfer
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.RootDensity Theory Theory.GoodOscillator
open scoped Classical

variable {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B]
  {D : Directions S.G B} {v : Realization S D}
  {Z : Type} {C : Center S.sig Z B}
variable {A : ClassicalGroup} {B' : Type} [Ring B'] [Algebra ℂ B']
  {D' : Directions A.G B'} {v' : Realization A D'}
  {Z' : Type} {C' : Center A.sig Z' B'}
  {R : Type} [Ring R] [Algebra ℂ R]
  {w : B →ₐ[ℂ] R} {w' : B' →ₐ[ℂ] R}

def Lifts {s a : Signature} (C : Center s Z B) (C' : Center a Z' B')
    (w : B →ₐ[ℂ] R) (w' : B' →ₐ[ℂ] R) : Prop :=
  ∀ z, ∃ z', w (C.incl z) = w' (C'.incl z')

def Substitution {s a : Signature} (C : Center s Z B) (C' : Center a Z' B') (z : Z) (z' : Z') : Prop :=
  ∀ l : List ℂ, l.length = a.dim/2 →
    C'.eval l z' = C.eval (l ++ Center.point (Neutral.tail s a)) z

variable {H : v.HarishChandra C} {H' : v'.HarishChandra C'}
  (t : Tests H H' w w') (hr : A.sig.dim/2 ≤ S.sig.dim/2)

include t hr

theorem Tests.spectral {z : Z} {z' : Z'} (he : w (C.incl z) = w' (C'.incl z')) :
    Substitution C C' z z' := by
  have he' : A.sig.dim/2 + (Center.point (Neutral.tail S.sig A.sig)).length = S.sig.dim/2 := by
    rw [point_length,Neutral.jump]
    omega
  have hh := separate H z
  rw [← he'] at hh
  refine interpolate (start S.sig A.sig) (separate H' z')
    (Separate.tail (Center.point (Neutral.tail S.sig A.sig)) hh) ?_
  intro u hu hp
  obtain ⟨f,hf,hf'⟩ := t.coefficient hr hu hp
  exact (hf' z').symm.trans ((congrArg f he.symm).trans (hf z))

theorem Tests.lift_iff (q : Lifts C C' w w') (z : Z) (z' : Z') :
    w (C.incl z) = w' (C'.incl z') ↔ Substitution C C' z z' := by
  refine ⟨fun h ↦ t.spectral hr h,fun h ↦ ?_⟩
  obtain ⟨y,hy⟩ := q z
  have he := C'.separates y z' (fun l hl ↦
    (t.spectral hr hy l hl).trans (h l hl).symm)
  exact hy.trans (congrArg w' he)

theorem Tests.unique_lift (q : Lifts C C' w w') (z : Z) :
    ∃! x : B', ∃ z' : Z', C'.incl z' = x ∧
      w (C.incl z) = w' x ∧ Substitution C C' z z' := by
  obtain ⟨y,hy⟩ := q z
  refine ⟨C'.incl y,⟨y,rfl,hy,t.spectral hr hy⟩,?_⟩
  rintro _ ⟨z',rfl,he,_⟩
  exact t.smaller (he.symm.trans hy)

theorem Tests.larger_kernel (q : Lifts C C' w w') (z y : Z) :
    w (C.incl z) = w (C.incl y) ↔
      ∀ l : List ℂ, l.length = A.sig.dim/2 →
        C.eval (l ++ Center.point (Neutral.tail S.sig A.sig)) z =
        C.eval (l ++ Center.point (Neutral.tail S.sig A.sig)) y := by
  obtain ⟨z',he⟩ := q z
  have h := t.spectral hr he
  rw [he,eq_comm,t.lift_iff hr q]
  exact forall_congr' fun l ↦ forall_congr' fun hl ↦ by rw [h l hl]

theorem Tests.surjective (q : Lifts C' C w' w) (φ : Z → Z')
    (hφ : ∀ z, w (C.incl z) = w' (C'.incl (φ z))) (z' : Z') :
    ∃ z, C'.incl (φ z) = C'.incl z' ∧ Substitution C C' z z' := by
  obtain ⟨z,he⟩ := q z'
  exact ⟨z,t.smaller ((hφ z).symm.trans he.symm),t.spectral hr he.symm⟩

end BMSZ.Howe.CenterTransfer
