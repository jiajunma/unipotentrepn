import CombUnipotent.Theory.SiegelCharacterRatio
import CombUnipotent.Analysis.OpenCellRallisSequence

/-! # All and only the factors of (7.21) -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} (P : F.SiegelFactors)

theorem other (hs : s = .B ∨ s = .D) {i j : Characters s} (h : i ≠ j) :
    P.ψ j = P.ψ i * sign P.chart.frame.native :=
  (alternatives _ hs (P.natural j) (P.natural i)).resolve_left
    (fun he ↦ h (P.distinct he.symm))

/-- The chosen factors exhaust the natural characters, including the two
genuine choices in the odd orthogonal row. -/
theorem complete {φ : P.chart.frame.native.large →* ℂ}
    (hφ : P.chart.frame.native.Natural φ) : ∃! i, P.ψ i = φ := by
  have he : ∃ i, P.ψ i = φ := by
    by_cases hs : s = .B ∨ s = .D
    · obtain ⟨i,j,hij⟩ := P.two hs
      rcases alternatives _ hs hφ (P.natural i) with h | h
      · exact ⟨i,h.symm⟩
      · exact ⟨j,(other P hs (fun he ↦ hij (congrArg P.ψ he))).trans h.symm⟩
    · push Not at hs
      exact ⟨first s,(P.all_single hs.1 hs.2 _ hφ).symm⟩
  obtain ⟨i,hi⟩ := he
  exact ⟨i,hi,fun j hj ↦ P.distinct (hj.trans hi.symm)⟩

theorem indexed (φ : P.chart.frame.native.large →* ℂ) :
    P.chart.frame.native.Natural φ ↔ ∃! i, P.ψ i = φ := by
  refine ⟨complete P,?_⟩
  rintro ⟨i,rfl,_⟩
  exact P.natural i

theorem sign_exists (hs : s = .B ∨ s = .D) :
    ∃ t, sign P.chart.frame.native t = -1 := by
  by_contra! hn
  obtain ⟨i,j,hij⟩ := P.two hs
  apply hij
  rw [other P hs (show i ≠ j from fun he ↦ hij (congrArg P.ψ he))]
  apply MonoidHom.ext
  intro t
  have he := (orientation_value P.chart.frame.native.siegel P.chart.frame.native.paper t).resolve_right
    (hn t)
  rw [MonoidHom.mul_apply,he,mul_one]

theorem type_D (P : F.SiegelFactors) (hs : s = .D) :
    ∃ i j, i ≠ j ∧ P.ψ i = 1 ∧ P.ψ j = sign P.chart.frame.native := by
  subst s
  have ht : P.chart.frame.native.Natural 1 :=
    ⟨continuous_const,fun _ ↦ one_pow 2,fun e ↦ nomatch e⟩
  obtain ⟨i,hi,_⟩ := complete P ht
  obtain ⟨j,hj,_⟩ := complete P (natural_twist _ (.inr rfl) ht)
  rw [one_mul] at hj
  refine ⟨i,j,?_,hi,hj⟩
  rintro rfl
  obtain ⟨t,ht⟩ := sign_exists P (.inr rfl)
  have he := DFunLike.congr_fun (hi.symm.trans hj) t
  rw [ht] at he
  exact (show (1 : ℂ) ≠ -1 by norm_num) he

end BMSZ.Theory.SiegelCharacter
