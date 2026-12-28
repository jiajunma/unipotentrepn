import CombUnipotent.Theory.SiegelDistributionAxis

/-! # Compact coordinates separating maps on the two isotropic planes -/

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
open CompactFrame

def Suppressed (X : Submodule ℂ V) (u : V →ₗ[ℂ] W) := ∀ x ∈ X, u x = 0

theorem contracts (u : V →ₗ[ℂ] W) (hu : Suppressed P.X u) :
    (axis P h).val u = (exp (-1) : ℂ) • u := by
  ext v
  obtain ⟨x,hx,y,hy,rfl⟩ := P.decompose v
  rw [axis_apply,LinearMap.smul_apply,map_add,P.scale_X _ hx,P.scale_Y _ hy,
    map_add,map_smul,map_smul,hu _ hx,smul_zero,zero_add,map_add,hu _ hx,zero_add]

theorem expands (u : V →ₗ[ℂ] W) (hu : Suppressed P.Y u) :
    (axis P h).val u = (exp 1 : ℂ) • u := by
  ext v
  obtain ⟨x,hx,y,hy,rfl⟩ := P.decompose v
  rw [axis_apply,LinearMap.smul_apply,map_add,P.scale_X _ hx,P.scale_Y _ hy,
    map_add,map_smul,map_smul,hu _ hy,smul_zero,add_zero,map_add,hu _ hy,add_zero]

structure Aligned (k : K n) : Prop where
  first : ∀ u, Suppressed P.X u → ∀ i, F.coordinates (U k) u (i,true) = 0
  last : ∀ u, Suppressed P.Y u → ∀ i, F.coordinates (U k) u (i,false) = 0

theorem aligned : ∃ k : K n, Aligned P h F k := by
  obtain ⟨w,T,hw,hT,he⟩ := (polar_axis P h F).diagonal
    (show 2*n = finrank ℝ (Phase n) by simp [Phase,finrank_euclideanSpace,mul_comm])
  obtain ⟨k,rfl⟩ := CompactFrame.onto T hT
  have ha (u : V →ₗ[ℂ] W) (i : Fin n × Bool) (a : ℝ)
      (hs : (axis P h).val u = (a : ℂ) • u) (hn : a ≠ exp (Weights.pm (w i.1) i.2)) :
      F.coordinates (U k) u i = 0 := by
    by_contra hv
    have hg := F.diagonal (axis P h) (U k) he u
    rw [hs,map_smul] at hg
    apply hn
    exact Complex.ofReal_injective (mul_right_cancel₀ hv (congrFun hg i))
  refine ⟨k,fun u hu i ↦ ha u (i,true) _ (contracts P h u hu) ?_,
    fun u hu i ↦ ha u (i,false) _ (expands P h u hu) ?_⟩
  · exact (Real.exp_lt_exp.mpr (show -1 < w i from lt_of_lt_of_le (by norm_num) (hw i))).ne
  exact (Real.exp_lt_exp.mpr (show -w i < 1 from lt_of_le_of_lt
    (neg_nonpos.mpr (hw i)) (by norm_num))).ne'

end BMSZ.Theory.SiegelDistribution
