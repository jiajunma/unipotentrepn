import CombUnipotent.Howe.CompactTwo
import CombUnipotent.MYD.DescentSignature

/-!
# Character and signature at an ordinary symplectic tie

Use the nonempty positive truncation of the computed cycle in
Section 11. This argument needs no identification with an
associated cycle of a representation.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

open DualPart

theorem truncation_positive {τ : PBP} {w : PPSet}
    (h : (τ.cycle w).truncPlus ≠ []) : 0 < τ.signature.1 := by
  have s : (τ.cycle w).HasSign (τ.signature.1,τ.signature.2) :=
    fun z hz ↦ (τ.cycle_valid_sign w z hz).2
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ h
  have a := congrArg Prod.fst (s.plus z hz)
  have b (E : ILS) (i : ℕ) : 0 ≤ (E.signAux i).1 := by
    induction E generalizing i with
    | nil => exact le_rfl
    | cons r l ih =>
      simp only [ILS.signAux,ILS.signRow]
      have h₁ : 0 ≤ ((i : ℤ) + 1) / 2 := by omega
      have h₂ : 0 ≤ ((i : ℤ) + 1) % 2 := by omega
      exact add_nonneg (by positivity) (ih _)
  rw [ILS.sign_eq_signAux] at a
  have := b z.2 0
  simp only at a
  omega

variable {x : ℕ} {xs : DualPart} (p : Paint (x :: x :: xs))

theorem tie_labels (hm : p.kind = .C ∨ p.kind = .M) :
    p.before = false ∧ 0 < p.tail.sign.1 := by
  cases p with
  | symp | orth => simp [Paint.kind] at hm
  | plain τ w h ht =>
    have he : τ.γ = .C ∨ τ.γ = .M := by
      change ordinary τ.γ = .C ∨ ordinary τ.γ = .M at hm
      cases eg : τ.γ <;> simp_all [ordinary]
    have h₀ := cm_tie_primitive h ht he rfl
    exact ⟨by simp [Paint.before,Ordinary.pre,h₀],
      truncation_positive (cm_tie_plus h ht he τ.isDescent_descended rfl)⟩

theorem tie_compact [CompactSpace (SourceGroup p).G] (hm : p.kind = .C ∨ p.kind = .M) :
    pre p = UnitaryCharacter.trivial _ ∧ (TargetGroup p.tail).sig.q = 0 := by
  obtain ⟨e,h⟩ := tie_labels p hm
  refine ⟨pre_off p e,?_⟩
  have r := (SourceGroup p).compact_iff_rank.mp inferInstance
  rw [SourceGroup,← p.dual,painted_signature] at r
  rw [TargetGroup,painted_signature]
  rcases hm with hm | hm <;>
    simp [Signature.rank,p.dual,hm,Kind.dual] at r ⊢ <;> omega

end BMSZ.Howe.SmoothTower
