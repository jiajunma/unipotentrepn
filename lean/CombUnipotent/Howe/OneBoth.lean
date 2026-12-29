import CombUnipotent.Howe.OneRow

/-!
# Both source characters in the oscillator on an orthogonal line

The two sums for the involution produce explicit witnesses. We do not
identify the normalization of the lift of that involution with the
bare pullback by reflection.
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


variable (hd : A.sig.dim = 1) (hs : S.sig.dim ≠ 0)
include hd hs

theorem both_characters :
    (∃ u ≠ 0, ∀ g, P.sourceOperators g u = u) ∧
    (∃ v ≠ 0, ∀ g, P.sourceOperators g v = fullDet A g • v) := by
  have h : A.sig.kind ≠ .M := by
    intro hm
    have e := ActualMargins.dim_parity A.sig
    simp [hm,hd] at e
  by_cases e : ∀ g : A.G, g = 1
  · refine ⟨⟨Vacuum.vector P.dim,vector_nonzero _,fun g ↦ ?_⟩,
      ⟨Vacuum.vector P.dim,vector_nonzero _,fun g ↦ ?_⟩⟩
    · rw [e g,map_one];rfl
    · rw [e g,map_one,map_one,one_smul];rfl
  obtain ⟨g,hg⟩ := not_forall.mp e
  have T (x) : P.sourceOperators g (P.sourceOperators g x) = x := by
    change (P.sourceOperators g * P.sourceOperators g) x = _
    rw [← map_mul,line_involution hd P.source h,map_one];rfl
  obtain ⟨u,hu⟩ := not_forall.mp (P.line_not_scalar hd h hg hs (-1) (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨v,hv⟩ := not_forall.mp (P.line_not_scalar hd h hg hs 1 one_ne_zero)
  rw [neg_one_smul] at hu
  rw [one_smul] at hv
  refine ⟨⟨P.sourceOperators g u + u,mt add_eq_zero_iff_eq_neg.mp hu,fun k ↦ ?_⟩,
    ⟨P.sourceOperators g v - v,sub_ne_zero.mpr hv,fun k ↦ ?_⟩⟩
  · rcases line_cases hd P.source h hg k with rfl|rfl
    · rw [map_one];rfl
    rw [map_add,T,add_comm]
  rcases line_cases hd P.source h hg k with rfl|he
  · rw [map_one,map_one,one_smul];rfl
  subst k
  rw [map_sub,T,line_negative hd P.source h hg,neg_one_smul,neg_sub]

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
