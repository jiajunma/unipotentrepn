import CombUnipotent.AC.LaurentBracket
import CombUnipotent.AC.CompactMean

/-! # Exactness of compact differences on sections and their reductions -/

noncomputable section
namespace BMSZ.AC.Compact
open Module Analysis.SectionTen.Moment OrbitFibre ClassicalSpace ClassicalSpace.PolarOrbit
open Filtered Relative
open scoped Classical

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Levels ℂ X} (a : G → Operator F 0)

theorem coefficients_rees (ha : Coefficients s fun g ↦ (a g).op) :
    Coefficients s fun g ↦ (a g).lift := by
  intro u l
  induction u using Relative.induction with
  | zero =>
    simp only [map_zero]
    exact (CoverRing.ring s).zero_mem
  | add x y hx hy =>
    simp only [map_add]
    exact (CoverRing.ring s).add_mem hx hy
  | term m x =>
    have h : Coefficients s (onPiece a m) :=
      ha.restrict (f := (F.piece m).subtype) (F.piece m).subtype_injective (fun _ _ ↦ rfl)
    simpa only [LinearMap.comp_apply,atom_compact] using h x (l.comp (atom F m))

theorem lift_mul (hm : ∀ g h x, (a g).op ((a h).op x) = (a (g*h)).op x)
    (g h : G) (u : F.rees) :
    (a g).lift ((a h).lift u) = (a (g*h)).lift u := by
  apply Subtype.ext
  funext n
  change (a g).op ((a h).op (u.val (n-0-0))) = (a (g*h)).op (u.val (n-0))
  rw [sub_zero,sub_zero,hm]

theorem strict_rees (hs : ClassicalCover s) (ha : Coefficients s fun g ↦ (a g).op)
    (hm : ∀ g h x, (a g).op ((a h).op x) = (a (g*h)).op x)
    {b : G → Module.End ℂ Y} {p : F.rees →ₗ[ℂ] Y} (hp : Function.Surjective p)
    (he : ∀ g u, p ((a g).lift u) = b g (p u)) :
    (Strict fun g ↦ (a g).op) ∧ (Strict fun g ↦ (a g).lift) ∧ Strict b := by
  have hc := coefficients_rees a ha
  refine ⟨ha.strict hs hm,hc.strict hs (lift_mul a hm),(hc.image hp he).strict hs ?_⟩
  intro g h y
  obtain ⟨u,rfl⟩ := hp y
  rw [← he,← he,← he,lift_mul a hm]

end BMSZ.AC.Compact
