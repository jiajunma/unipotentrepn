import CombUnipotent.Theory.SiegelDistributionAlignment

/-! # The position coordinates are exactly restriction to the native plane -/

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
variable {P h F} {k : K n} (a : Aligned P h F k)

include a in
theorem first_zero (u : V →ₗ[ℂ] W) :
    (∀ i, F.coordinates (U k) u (i,true) = 0) ↔ Suppressed P.X u := by
  refine ⟨fun h₀ ↦ ?_,a.first u⟩
  let v := u.comp P.proj
  have hh : Suppressed P.Y v := by
    intro x hx
    change u (P.proj x) = 0
    rw [P.proj_Y hx,map_zero]
  have he : Suppressed P.X (u-v) := by
    intro x hx
    change u x - u (P.proj x) = 0
    rw [P.proj_X hx,sub_self]
  have hv : v = 0 := by
    apply (F.coordinates (U k)).injective
    rw [map_zero]
    funext ⟨i,b⟩
    cases b
    · exact a.last _ hh i
    have h' := a.first _ he i
    rw [map_sub,Pi.sub_apply,h₀,zero_sub,neg_eq_zero] at h'
    exact h'
  rwa [hv,sub_zero] at he

include a in
theorem last_zero (u : V →ₗ[ℂ] W) :
    (∀ i, F.coordinates (U k) u (i,false) = 0) ↔ Suppressed P.Y u := by
  refine ⟨fun h₀ ↦ ?_,a.last u⟩
  let v := u.comp P.proj
  have hh : Suppressed P.Y v := by
    intro x hx
    change u (P.proj x) = 0
    rw [P.proj_Y hx,map_zero]
  have he : Suppressed P.X (u-v) := by
    intro x hx
    change u x - u (P.proj x) = 0
    rw [P.proj_X hx,sub_self]
  have hv : u = v := by
    apply sub_eq_zero.mp
    apply (F.coordinates (U k)).injective
    rw [map_zero]
    funext ⟨i,b⟩
    cases b
    · rw [map_sub,Pi.sub_apply,h₀,a.last _ hh,sub_zero]
      rfl
    exact a.first _ he i
  rwa [hv]

end BMSZ.Theory.SiegelDistribution
