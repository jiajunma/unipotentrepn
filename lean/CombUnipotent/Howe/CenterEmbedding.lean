import CombUnipotent.Howe.CenterRows

/-!
# Spectral comparison under a change of oscillator model

Injectivity allows an algebraic coefficient to be extended across
the comparison. For lifting operators in the other direction the
same comparison suffices without injectivity. Only differential
operators on the original sets of generators need be compared.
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


variable {H : v.HarishChandra C} {H' : v'.HarishChandra C'}
  {P : Type} [Ring P] [Algebra ℂ P]

theorem Tests.push (e : R →ₐ[ℂ] P) (he : Function.Injective e) (t : Tests H H' w w') :
    Tests H H' (e.comp w) (e.comp w') := by
  obtain ⟨g,hg⟩ := e.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  intro u hu hp
  obtain ⟨f,a,b⟩ := t u hu hp
  refine ⟨f.comp g,?_,?_⟩
  · have eq : (f.comp g).comp (e.comp w).toLinearMap = f.comp w.toLinearMap := by
      ext x
      exact congrArg f (DFunLike.congr_fun hg (w x))
    rwa [eq]
  have eq : (f.comp g).comp (e.comp w').toLinearMap = f.comp w'.toLinearMap := by
    ext x
    exact congrArg f (DFunLike.congr_fun hg (w' x))
  rwa [eq]

theorem Tests.change (e : R →ₐ[ℂ] P) (he : Function.Injective e) :
    Tests H H' (e.comp w) (e.comp w') ↔ Tests H H' w w' := ⟨Tests.pull e,Tests.push e he⟩

theorem Lifts.map (e : R →ₐ[ℂ] P) (q : Lifts C C' w w') :
    Lifts C C' (e.comp w) (e.comp w') := by
  intro z
  obtain ⟨y,hy⟩ := q z
  exact ⟨y,congrArg e hy⟩

theorem Lifts.change (e : R →ₐ[ℂ] P) (he : Function.Injective e) :
    Lifts C C' (e.comp w) (e.comp w') ↔ Lifts C C' w w' := by
  refine ⟨fun q z ↦ ?_,Lifts.map e⟩
  obtain ⟨y,hy⟩ := q z
  exact ⟨y,he hy⟩

theorem Tests.generators (e : R →ₐ[ℂ] P) (he : Function.Injective e)
    {r : B →ₐ[ℂ] P} {r' : B' →ₐ[ℂ] P}
    (a : ∀ z : D.generators, e (w z) = r z)
    (b : ∀ z : D'.generators, e (w' z) = r' z) (t : Tests H H' w w')
    (q : Lifts C C' w w') : Tests H H' r r' ∧ Lifts C C' r r' := by
  have h : e.comp w = r := AlgHom.ext_of_adjoin_eq_top D.span (fun z hz ↦ a ⟨z,hz⟩)
  have h' : e.comp w' = r' := AlgHom.ext_of_adjoin_eq_top D'.span (fun z hz ↦ b ⟨z,hz⟩)
  rw [← h,← h']
  exact ⟨Tests.push e he t,Lifts.map e q⟩

end BMSZ.Howe.CenterTransfer
