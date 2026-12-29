import CombUnipotent.Howe.CenterTails

/-!
# Joint highest weight tests for invariant central operators

Only the two triangular actions on a single normalized coefficient
are required, on every partition of length the smaller rank. At this
point neither containment nor separation of the operator images is used.
-/

noncomputable section
namespace BMSZ.Howe.CenterTransfer
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.RootDensity Theory Theory.GoodOscillator
open scoped Classical

theorem permuted {s : Signature} {Z R : Type} (C : Center s Z R)
    (l r : List ℂ) (z : Z) :
    C.eval (l ++ r.reverse.map Neg.neg) z = C.eval (l ++ r) z := by
  unfold Center.eval
  rw [List.map_append,List.map_append,List.map_map]
  have h : (fun x : ℂ ↦ x ^ 2) ∘ Neg.neg = fun x : ℂ ↦ x ^ 2 := by
    funext x
    simp
  rw [h]
  apply congrArg (C.value z)
  exact Multiset.coe_eq_coe.mpr (List.Perm.append_left _ ((List.reverse_perm r).map _))

theorem padding_eval {s a : Signature} {Z R : Type} (C : Center s Z R)
    (l : List ℂ) (z : Z) :
    C.eval (l ++ padding s a) z = C.eval (l ++ Center.point (Neutral.tail s a)) z := by
  by_cases h : s.kind = .B ∨ s.kind = .D ∨ s.kind = .Dstar
  · rw [orthogonal_padding h]
  have h' : s.kind = .M ∨ s.kind = .C ∨ s.kind = .Cstar := by
    cases e : s.kind <;> simp [e] at h ⊢
  rw [symplectic_padding h',permuted]

variable {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B]
  {D : Directions S.G B} {v : Realization S D}
  {Z : Type} {C : Center S.sig Z B}
variable {A : ClassicalGroup} {B' : Type} [Ring B'] [Algebra ℂ B']
  {D' : Directions A.G B'} {v' : Realization A D'}
  {Z' : Type} {C' : Center A.sig Z' B'}
  {R : Type} [Ring R] [Algebra ℂ R]
  {w : B →ₐ[ℂ] R} {w' : B' →ₐ[ℂ] R}

/-- A test coefficient for every partition padded to the smaller rank.
The target and source are ordered as in the integral lift. -/
def Tests (H : v.HarishChandra C) (H' : v'.HarishChandra C')
    (w : B →ₐ[ℂ] R) (w' : B' →ₐ[ℂ] R) : Prop :=
  ∀ u : List ℕ, u.length = A.sig.dim/2 → u.Pairwise (· ≥ ·) →
    ∃ f : Module.Dual ℂ R,
      Highest H.roots (top S.sig A.sig u) (f.comp w.toLinearMap) ∧
      Highest H'.roots (sample (start S.sig A.sig) u) (f.comp w'.toLinearMap)

variable {H : v.HarishChandra C} {H' : v'.HarishChandra C'}

theorem Tests.pull {P : Type} [Ring P] [Algebra ℂ P] (e : R →ₐ[ℂ] P)
    (t : Tests H H' (e.comp w) (e.comp w')) : Tests H H' w w' := by
  intro u hu h
  obtain ⟨f,hf,hf'⟩ := t u hu h
  exact ⟨f.comp e.toLinearMap,hf,hf'⟩

theorem Tests.coefficient (t : Tests H H' w w') (hr : A.sig.dim/2 ≤ S.sig.dim/2)
    {u : List ℕ} (hu : u.length = A.sig.dim/2) (hp : u.Pairwise (· ≥ ·)) :
    ∃ f : Module.Dual ℂ R,
      (∀ z, f (w (C.incl z)) =
        C.eval (sample (start S.sig A.sig) u ++ Center.point (Neutral.tail S.sig A.sig)) z) ∧
      (∀ z', f (w' (C'.incl z')) = C'.eval (sample (start S.sig A.sig) u) z') := by
  obtain ⟨f,hf,hf'⟩ := t u hu hp
  refine ⟨f,fun z ↦ ?_,fun z' ↦ hf'.eval H' ((sample_length _ _).trans hu) z'⟩
  exact (hf.eval H (top_length hr hu) z).trans (padding_eval _ _ _)

theorem Tests.smaller (t : Tests H H' w w') {z y : Z'}
    (he : w' (C'.incl z) = w' (C'.incl y)) : C'.incl z = C'.incl y := by
  apply C'.separates
  apply interpolate (start S.sig A.sig) (separate H' z) (separate H' y)
  intro u hu h
  obtain ⟨f,_,hf⟩ := t u hu h
  have hlen : (sample (start S.sig A.sig) u).length = A.sig.dim/2 :=
    (sample_length _ _).trans hu
  exact (hf.eval H' hlen z).symm.trans ((congrArg f he).trans (hf.eval H' hlen y))

end BMSZ.Howe.CenterTransfer
