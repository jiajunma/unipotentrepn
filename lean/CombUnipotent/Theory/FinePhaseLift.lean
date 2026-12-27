import CombUnipotent.Theory.FinePhaseDeck

/-! # Assemble the Cartesian square (2.6) from a character with finite compact tests -/

noncomputable section

namespace BMSZ.Theory.FinePhase
open Matrix Submodule
open scoped Classical InnerProductSpace RealInnerProductSpace

open BMSZ.Orbit
open GLPrincipal (Factors)
open GLUnitary (Piece)
variable {b : DualPart}
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open GLUnitary (standard project)
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ}
open Analysis.SectionTen.InductionStep
open ClassicalGroup.NativeMiddle
open FineMatrix.Native
variable (S : ClassicalGroup) (d : S.CoverData) (hm : S.sig.kind = .M)
    (F : Frame S.space n) (e : Fin n ≃ Slots b)
open FineSections (toParabolic)
variable (ζ : (full S).parabolic F e →* ℂ)

/-- Algebraic law of (2.6), continuity and the normalizations on a
single deck lift and one reflection over each block. -/
structure Checks : Prop where
  continuous : Continuous ζ
  square : ∀ q, ζ q ^ 2 = GLUnitary.signDet _ ((full S).levi F e q).val
  central : ∃ z : ((full S).parabolic F e).comap (full S).compact.subtype,
    projection (full S) F e z = 1 ∧ character S d z.val = -1 ∧ ζ (toParabolic _ _ z) = -1
  reflection : ∀ i : Fin b.length, ∃ (v : Euclid (Piece b i)) (_ : ‖v‖ = 1)
      (k : ((full S).parabolic F e).comap (full S).compact.subtype),
    projection (full S) F e k = single i (ℝ ∙ v)ᗮ.reflection ∧
    ζ (toParabolic _ _ k) = character S d k.val

variable {S d F e ζ}
namespace Checks
variable (t : Checks S d F e ζ)
  (hs : Spans F) (hχ : FineExterior.Half ((full S).rho F) (character S d))
include t hs hχ hm

theorem compact : ζ.comp (toParabolic _ (full S).compact) =
    (character S d).comp (((full S).parabolic F e).comap (full S).compact.subtype).subtype := by
  apply phase
  refine ⟨?_,t.reflection⟩
  intro k hk
  obtain ⟨z,hz,hc,he⟩ := t.central
  rcases sheets S d hm F e hs hχ z hz hc k hk with rfl|rfl
  · rw [map_one,map_one]
  exact he.trans hc.symm

/-- The actual lift. In particular no separate continuous section
of the two-fold covering map has to be chosen. -/
def lift : (full S).Lift F e (character S d) where
  map := (((standard b ℝ).subtype.comp ((full S).levi F e)).prod ζ.toHomUnits).codRestrict
    (GLUnitary.cover (Slots b)) (fun q ↦ (GLUnitary.mem_cover _).mpr (t.square q))
  cont := by
    apply continuous_induced_rng.mpr
    have hf := continuous_subtypeVal.comp
      ((full S).levi_continuous F e (full_coefficients _))
    have hz : Continuous ζ.toHomUnits := by
      apply Units.continuous_iff.mpr
      refine ⟨t.continuous,?_⟩
      have h := t.continuous.comp (continuous_inv (G := (full S).parabolic F e))
      refine h.congr ?_
      intro q
      exact congrArg Units.val (map_inv ζ.toHomUnits q)
    exact hf.prodMk hz
  over _ := rfl
  phase k := DFunLike.congr_fun (t.compact hm hs hχ) k

theorem character_lift :
    (GLUnitary.chi _).comp (t.lift hm hs hχ).map = ζ := rfl

end Checks

end BMSZ.Theory.FinePhase
