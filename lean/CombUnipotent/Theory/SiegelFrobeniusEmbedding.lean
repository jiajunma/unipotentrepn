import CombUnipotent.Theory.SiegelFrobeniusUpper

/-! # Embedding a single full lift using only its parabolic distribution -/

noncomputable section

namespace BMSZ.Theory.SiegelFrobenius
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (i : Cases s xs)
open StarExact.IntegralTests

/-- Each upper oscillator has one Siegel distribution for a natural
character. No choice of factor or comparison map is part of this input. -/
def Boundary : Prop :=
  ∀ j, ∃ ψ, P.chart.frame.native.Natural ψ ∧
    Nonempty (Distribution (F.d j) (F.χ j) (P.chart.frame.native.char ψ))

theorem realizes (h : Boundary P) :
    ∃ j, ∃ e : F.space i →L[ℂ] (P.series j).X,
      Function.Injective e ∧ e (SiegelRankOne.vector F i) ≠ 0 ∧
      (∀ g x, e (F.action i g x) = (P.series j).τ g (e x)) ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ a, (P.normalized j).compact (e (SiegelRankOne.vector F i)) a =
        weight F i a * c := by
  obtain ⟨ψ,hψ,⟨T⟩⟩ := h i
  obtain ⟨j,rfl,_⟩ := SiegelCharacter.complete P hψ
  obtain ⟨e,he,hg⟩ := descent (P.normalized j) T
  have he' (g x) : e (F.action i g x) = (P.series j).τ g (e x) := hg g x
  have h₁ : (P.normalized j).compact (e (SiegelRankOne.vector F i)) 1 =
      T.eval (Vacuum.vector (F.n i)) := by
    rw [SiegelRankOne.vector,SiegelVacuum.vector_eq]
    exact (DFunLike.congr_fun (he _) 1).trans (T.one _)
  have hn : e (SiegelRankOne.vector F i) ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₁
    exact T.detects h₁.symm
  refine ⟨j,e,?_,hn,he',_,T.detects,fun a ↦ ?_⟩
  · apply (LinearMap.ker_eq_bot (f := e.toLinearMap)).mp
    rcases simple F i e.ker e.isClosed_ker (fun g x hx ↦ by
      change e (F.action i g x) = 0
      rw [he',show e x = 0 from hx,map_zero]) with hu|hu
    · exact hu
    exact (hn (show _ ∈ e.ker from hu.symm ▸ Submodule.mem_top)).elim
  · rw [← ScalarSection.translate,← he',Subgroup.subtype_apply,vector,map_smul,map_smul,smul_apply,smul_eq_mul,h₁]

end BMSZ.Theory.SiegelFrobenius
