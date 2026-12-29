import CombUnipotent.AC.HCIrreducible

/-! # Induction through a simple quotient on each composition step -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}

/-- Use the ascending chain condition to choose a simple quotient,
and descend on the range inside the original module. -/
theorem FiniteLength.induction (h : M.FiniteLength)
    (P : ∀ (T : Type) [AddCommGroup T] [Module ℂ T], HC s T → Prop)
    (zero : ∀ (T : Type) [AddCommGroup T] [Module ℂ T] (A : HC s T), Subsingleton T → P T A)
    (step : ∀ (T : Type) [AddCommGroup T] [Module ℂ T] (A : HC s T) (U : A.Parts),
      (quotient U.prop).Irreducible → P U.val (sub U.prop) → P T A) : P X M := by
  let D (U : M.Parts) := ∀ (T : Type) [AddCommGroup T] [Module ℂ T] (A : HC s T)
    (f : T →ₗ[ℂ] X), Respects A M f → Function.Injective f → f.range = U.val → P T A
  have go (U : M.Parts) : D U := by
    induction U using h.dcc.induction with
    | h U ih =>
      intro T _ _ A f hf hi he
      rcases subsingleton_or_nontrivial T with hz | hn
      · exact zero T A hz
      obtain ⟨W,hw,hs⟩ := maximal (hf.of_injective hi h)
      apply step T A W hs
      let g := f.comp W.val.subtype
      have hg := hf.comp (inclusion W.prop)
      have lt : g.range < U.val := by
        rw [← he]
        change (f.comp W.val.subtype).range < f.range
        rw [LinearMap.range_comp,Submodule.range_subtype]
        have hlt := Submodule.map_strictMono_of_injective hi (lt_top_iff_ne_top.mpr hw)
        rwa [Submodule.map_top] at hlt
      exact ih ⟨g.range,hg.range⟩ lt W.val (sub W.prop) g hg (hi.comp W.val.subtype_injective) rfl
  exact go ⟨LinearMap.range (LinearMap.id : X →ₗ[ℂ] X),(respects_id M).range⟩ X M LinearMap.id
    (respects_id M) (fun _ _ e ↦ e) rfl

end BMSZ.AC.HC
