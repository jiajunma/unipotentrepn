import CombUnipotent.Theory.SiegelDistributionPositive

/-! # The split axis adapted to the native Siegel plane -/

noncomputable section

namespace BMSZ.Theory.SiegelDistribution
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open ClassicalSpace SiegelSeed
open Real (exp)
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] {C : ClassicalSpace V} {D : ClassicalSpace W}
  (P : SiegelSeed.Frame C) (h : C.IsHoweDual D) {n : ℕ}
  (F : Adapted (C.howeSpace D h) n)

def axis := pair h (P.dilate (-1)) 1

theorem axis_apply (u : V →ₗ[ℂ] W) (x : V) : (axis P h).val u x = u (P.scale 1 x) := by
  change u (P.scale (- -1) x) = _
  rw [neg_neg]

omit [FiniteDimensional ℂ V] in
theorem reflects (t : ℝ) (v : V) :
    (P.dilate t).val (C.L ((P.dilate t).val v)) = C.L v := by
  change P.scale t (C.L (P.scale t v)) = _
  obtain ⟨x,hx,y,hy,rfl⟩ := P.decompose v
  rw [map_add,P.scale_X _ hx,P.scale_Y _ hy,map_add,map_smul,map_smul,map_add,map_smul,
    map_smul,P.scale_Y _ (P.LX hx),P.scale_X _ (P.LY hy),smul_smul,smul_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Real.exp_add,← Real.exp_add,
    add_neg_cancel,neg_add_cancel,Real.exp_zero,Complex.ofReal_one,one_smul,one_smul,map_add]

theorem axes (u : V →ₗ[ℂ] W) (hu : u ≠ 0) (a : ℝ)
    (he : (axis P h).val u = (a : ℂ) • u) : a = exp 1 ∨ a = exp (-1) := by
  have hi (x : V) (hx : u x ≠ 0) (b : ℝ) (hb : P.scale 1 x = (b : ℂ) • x) : a = b := by
    have h' := DFunLike.congr_fun he x
    rw [axis_apply,hb,map_smul,LinearMap.smul_apply] at h'
    exact Complex.ofReal_injective (smul_left_injective ℂ hx h'.symm)
  by_cases hx : ∃ x ∈ P.X, u x ≠ 0
  · obtain ⟨x,hx,hv⟩ := hx
    exact .inl (hi x hv _ (P.scale_X _ hx))
  push Not at hx
  by_cases hy : ∃ y ∈ P.Y, u y ≠ 0
  · obtain ⟨y,hy,hv⟩ := hy
    exact .inr (hi y hv _ (P.scale_Y _ hy))
  push Not at hy
  exfalso
  apply hu
  ext v
  obtain ⟨x,hu,y,hv,rfl⟩ := P.decompose v
  rw [map_add,hx _ hu,hy _ hv,zero_add]
  rfl

theorem polar_axis : Symplectic.Polar (turn n) (F.act (axis P h)) := by
  refine F.polar _ (pair_reverse (hd := h) _ _ (reflects P (-1)) (fun _ ↦ rfl)) ?_
  intro u hu a he
  rcases axes P h u hu a he with rfl|rfl <;> exact Real.exp_pos _

end BMSZ.Theory.SiegelDistribution
