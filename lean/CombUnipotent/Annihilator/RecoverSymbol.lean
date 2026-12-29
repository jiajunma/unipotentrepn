import CombUnipotent.Annihilator.PBWComparison
import CombUnipotent.Theory.MixedBoundProjectedLinear

/-!
# Recovering all the redundant symbol coordinates from a point in the Lie dual

A point of the symbol quotient is linear on the degree one generators and
kills the copies of the scalars. Its value on the actual Lie generators
therefore suffices to recover every coordinate.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.PBW
open BMSZ.Theory.MixedBound BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Module MvPolynomial
open scoped Classical Pointwise

variable {R 𝔤 : Type} [Ring R] [Algebra ℂ R] [AddCommGroup 𝔤] [Module ℂ 𝔤] (P : PBW 𝔤 R)
    {I J : TwoSidedIdeal R}


theorem zeroes_iff (I : TwoSidedIdeal R) (ξ : Dual ℂ 𝔤) :
    ξ ∈ P.variety I ↔ ∃ l : Dual ℂ P.filt.V, l.comp P.gen = ξ ∧
      ⇑(l.comp (coordinates P.filt).choose) ∈ zeroes P.filt I := by
  simp only [P.variety_iff,support_iff]

theorem vanishes_scalar (y : Coordinate P.filt.V → ℂ) (hy : y ∈ zeroes P.filt I)
    (a : Coordinate P.filt.V) (ha : ((coordinates P.filt).choose a).val ∈ (1 : Submodule ℂ R)) :
    y a = 0 := by
  have e : observed P.filt I (X a) = 0 := by
    rw [observed_variable,principal_zero]
    refine ⟨_,?_,rfl⟩
    change ((coordinates P.filt).choose a).val ∈ P.filt.V ^ 0
    rwa [pow_zero]
  exact (eval_X a).symm.trans (hy (X a) e)

theorem descends (y : Coordinate P.filt.V → ℂ) (hy : y ∈ zeroes P.filt I) :
    ∃ l : Dual ℂ P.filt.V, ⇑(l.comp (coordinates P.filt).choose) = y := by
  have h : functional P.filt I y hy ∈ (coordinates P.filt).choose.ker.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro a ha
    apply P.vanishes_scalar y hy a
    rw [LinearMap.mem_ker.mp ha,Submodule.coe_zero]
    exact Submodule.zero_mem _
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h
  obtain ⟨l,hl⟩ := h
  exact ⟨l,funext fun a ↦ DFunLike.congr_fun hl a⟩

theorem kills_one (l : Dual ℂ P.filt.V)
    (hl : ⇑(l.comp (coordinates P.filt).choose) ∈ zeroes P.filt I) (a : P.filt.V)
    (ha : a.val = 1) : l a = 0 := by
  obtain ⟨b,rfl⟩ := (coordinates P.filt).choose_spec a
  exact P.vanishes_scalar _ hl b (by rw [ha]; exact Submodule.one_le.mp le_rfl)

theorem determines {l t : Dual ℂ P.filt.V}
    (hl : ⇑(l.comp (coordinates P.filt).choose) ∈ zeroes P.filt I)
    (ht : ⇑(t.comp (coordinates P.filt).choose) ∈ zeroes P.filt J)
    (he : l.comp P.gen = t.comp P.gen) : l = t := by
  let E := (l - t).ker
  have h : P.filt.V ≤ E.map P.filt.V.subtype := by
    refine P.span.le.trans (Submodule.span_le.mpr ?_)
    rintro x (rfl|⟨X,rfl⟩)
    · let a : P.filt.V := ⟨1,Submodule.one_le.mp P.filt.unit⟩
      exact ⟨a,LinearMap.mem_ker.mpr (sub_eq_zero.mpr
        ((P.kills_one l hl a rfl).trans (P.kills_one t ht a rfl).symm)),rfl⟩
    exact ⟨P.gen X,LinearMap.mem_ker.mpr (sub_eq_zero.mpr (LinearMap.congr_fun he X)),rfl⟩
  apply LinearMap.ext
  intro x
  obtain ⟨a,ha,he⟩ := h x.prop
  have hx : a = x := Subtype.ext he
  subst a
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp ha)

theorem zeroes_subset (h : P.variety I ⊆ P.variety J) :
    zeroes P.filt I ⊆ zeroes P.filt J := by
  intro y hy
  obtain ⟨l,rfl⟩ := P.descends y hy
  obtain ⟨t,e,ht⟩ := (P.zeroes_iff J _).mp (h ((P.zeroes_iff I _).mpr ⟨l,rfl,hy⟩))
  rw [P.determines hy ht e.symm]
  exact ht

end BMSZ.Counting.Continuation.AV.PBW
