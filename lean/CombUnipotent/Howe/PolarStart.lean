import CombUnipotent.Howe.PolarTower
import CombUnipotent.Howe.OneSpace
import CombUnipotent.Analysis.SharpReversePhase

/-!
# Evaluating the compact test at the first row

The possible source dimensions are zero and one. A genuine character at
dimension zero cancels the oscillator even on the two element cover. In
dimension one there are two possible factors of the full determinant.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical InnerProductSpace
open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Analysis.Sharp
open scoped ComplexConjugate

open Symplectic.Two

variable {S A : ClassicalGroup} (Q : SchrödingerPair S A)

theorem compact_source_character (k : A.native.K) :
    Q.sourceCharacter k =
      Q.source.standard.line.value k.val ^ exponent A.sig.kind (imbalance S.sig) := by
  rw [← source_phase,Q.normalized.value S.native.K.one_mem k.prop,zeta,
    Q.target.standard.line.one,one_zpow,one_mul]

theorem compact_target_character (k : S.native.K) :
    Q.targetCharacter k =
      Q.target.standard.line.value k.val ^ (-exponent S.sig.kind (imbalance A.sig)) := by
  rw [← target_phase,Q.normalized.value k.prop A.native.K.one_mem,zeta,
    Q.source.standard.line.one,one_zpow,mul_one]

theorem source_character_one (h : ¬unitaryGrade A.sig.kind) (k : A.native.K) :
    Q.sourceCharacter k = 1 := by
  rw [compact_source_character,exponent_zero h,zpow_zero]

variable (P : Choices) {x : ℕ} (p : Paint [x])

theorem phase_origin :
    ∃ χ : UnitaryCharacter (SourceGroup p).G, InitialCharacter (S := SourceGroup p) χ ∧
      ∀ k : (SourceGroup p).native.K, priorPhase P p k = χ.val k.val := by
  have change (s : Kind) (e : p.tail.kind = s) :
      ∃ χ : UnitaryCharacter (groupAt s p.tail.sign).G,
        InitialCharacter (S := groupAt s p.tail.sign) χ ∧
        ∀ k, changeKind e (rowPhase P p.tail) k = χ.val k.val := by
    subst s
    exact ⟨first p.tail,origin_correct _ _,fun _ ↦ rfl⟩
  exact change _ p.dual

theorem aligned_zero (h : (SourceGroup p).sig.dim = 0) : Aligned P p := by
  let R := P (row_pair p)
  obtain ⟨χ,hχ,e⟩ := phase_origin P p
  refine ⟨trivial,fun k ↦ ?_⟩
  rw [inputPhase,e]
  apply smul_left_injective ℂ (Heisenberg.vector_nonzero R.dim)
  change ((pre p).val k.val * χ.val k.val * R.sourceCharacter k) • Vacuum.vector R.dim =
    (1 : ℂ) • Vacuum.vector R.dim
  rw [mul_smul,one_smul,← R.character_action]
  exact sign_zero p R hχ h _ _

theorem aligned_line (h : (SourceGroup p).sig.dim = 1) :
    Aligned P p ↔ ∀ k : (SourceGroup p).native.K, lineSign p k.val = 1 := by
  have hk : ¬unitaryGrade (SourceGroup p).sig.kind := by
    rw [source_kind,source_one_kind p h]
    simp [unitaryGrade,Kind.dual]
  obtain ⟨χ,hχ,e⟩ := phase_origin P p
  rw [Aligned,show Aligned P p.tail = True from rfl,true_and]
  simp only [MatchesVacuum,inputPhase,e,sign_line p hχ h,source_character_one _ hk,mul_one]

end BMSZ.Howe.SmoothTower
