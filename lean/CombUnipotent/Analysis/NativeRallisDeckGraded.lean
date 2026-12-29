import CombUnipotent.Analysis.NativeRallisDeckAlgebra
import CombUnipotent.Analysis.IntegralThetaCompact

/-! # Descent of a sign from the associated graded module -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.QuotientDual
open scoped Classical

variable {V X G K I : Type} [Group G] [Group K] [Fintype I]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {F : Layers V X} {P : Paths V G I} {i : K →* G} {π : G →* (X →L[ℂ] X)}

theorem move_down (a : Layers.Good P i (⇑π) F) (k : K)
    (h : ∀ v, a.compact k v = -v) (n : ℕ) (x : X) (hx : x ∈ F.space (n+1)) :
    π (i k) x + x ∈ F.space n := by
  let y : F.sections := ⟨fun j ↦ if j = n+1 then x else 0,by
    refine ⟨fun j ↦ ?_,n+2,fun j hj ↦ ite_eq_right (by omega)⟩
    dsimp only
    split
    · subst j
      exact hx
    exact Submodule.zero_mem _⟩
  have hm : a.sequence k y + y ∈ F.lower := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change F.lower.mkQ (a.sequence k y + y) = 0
    rw [map_add,← a.graded_mk]
    exact add_eq_zero_iff_eq_neg.mpr (h (F.lower.mkQ y))
  have he : y.val (n+1) = x := by simp [y]
  have hb : π (i k) (y.val (n+1)) + y.val (n+1) ∈ F.space n := hm n
  rwa [he] at hb

theorem finite_sign (a : Layers.Good P i (⇑π) F) (k : K)
    (hz : i k * i k = 1) (h : ∀ v, a.compact k v = -v)
    (x : X) (hx : FiniteOrbit i (⇑π) x) : π (i k) x = -x := by
  have hu (y : X) : π (i k) (π (i k) y) = y := by
    rw [← mul_apply_eq_comp,← map_mul,hz,map_one,one_apply_eq_self]
  obtain ⟨n,hn⟩ := a.exhaustive x hx
  exact filtered_sign F.space F.start (π (i k)).toLinearMap hu (move_down a k h) n x hn

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
