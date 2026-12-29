import CombUnipotent.Howe.OneTensor

/-!
# The two starting dimensions in the recursion

Dimension one can occur only in type B. The dual row then has
positive dimension since it has type M and a positive first part.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual StarExact.Decay
open scoped Classical ComplexConjugate
open BMSZ.Howe.CompactSource
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

namespace SchrödingerPair
variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
variable (P : SchrödingerPair S A)
open BMSZ.Howe.SmoothTower Symplectic.Two


theorem small_nonzero (a : CasselmanWallach P.source π) [Nontrivial E]
    (hπ : Genuine A.native.defining π) (hd : A.sig.dim ≤ 1)
    (hs : A.sig.dim = 1 → S.sig.dim ≠ 0) :
    Nontrivial (LiftSpace P.ω π) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h|h
  · exact P.nonzero_zero_source a h hπ
  apply P.nonzero_orthogonal_line a h _ (hs h)
  intro hm
  have e := ActualMargins.dim_parity A.sig
  simp [hm,h] at e

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open Analysis (Kind)
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters

variable {xs : DualPart} {x : ℕ} (p : Paint (x :: xs))

theorem source_one_kind (h : (SourceGroup p).sig.dim = 1) : p.kind = .M := by
  have e := Analysis.ActualMargins.dim_parity (SourceGroup p).sig
  rw [source_kind,h] at e
  cases k : p.kind <;> simp [k,Kind.dual] at e ⊢

theorem source_one_target (h : (SourceGroup p).sig.dim = 1) : (TargetGroup p).sig.dim ≠ 0 := by
  have e := painted_dimension p
  have hx : 0 < x := (GoodParameter.parameter p).orbit.head_pos
  have k : p.kind.shift = 0 := by rw [source_one_kind p h]; rfl
  rw [k,List.sum_cons,add_zero] at e
  have en : (groupAt p.kind p.sign).sig.dim = x + xs.sum := by exact_mod_cast e
  rw [TargetGroup,en]
  omega

theorem first_source (b : Paint [x]) : (SourceGroup b).sig.dim ≤ 1 := by
  rw [SourceGroup,← b.dual,empty_dimension]
  split <;> decide

end BMSZ.Howe.SmoothTower
