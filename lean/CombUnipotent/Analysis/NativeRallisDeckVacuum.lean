import CombUnipotent.Analysis.NativeRallisDeckSpace
import CombUnipotent.Analysis.ThetaTensor

/-! # Agreement with the vacuum average in the Schrödinger model -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open QuotientDual StarExact StarExact.Decay
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open BMSZ.Analysis.Positive Symplectic Heisenberg Symplectic.Two
open Moment.Cycle.Stabilizer.SquareRoot
open scoped Classical

variable {S A : ClassicalGroup} (P : SchrödingerPair S A) (z : SchrödingerPair.Deck A)

theorem deck_rep :
    A.native.defining.data.rep z.k.val = 1 := by
  change A.matrix.rep (A.native.cover.proj z.k.val) = _
  rw [z.kernel, map_one]
  rfl

include P in
theorem deck_sign (hn : z.k.val ≠ 1) : Sign z.k.val := by
  have h := deck_rep z
  exact ⟨by by_contra he; exact hn (P.source.standard.faithful he (h.trans (map_one _).symm)),
    h,hn⟩

theorem character (hn : z.k.val ≠ 1) : P.sourceCharacter z.k = -1 := by
  have hm := (deck_sign P z hn).1
  have hs : S.sig.kind = .B := by
    have he : S.sig.kind = A.sig.kind.dual := by rw [P.dual]; cases S.sig.kind <;> rfl
    rw [he,hm]
    rfl
  change (src S A).vacuum (compact P.source.standard.line z.k) = -1
  rw [src,vacuum,compact_line P.source.standard.line (Or.inr (Or.inl hm)),
    (Fock.metaplectic_sign hm (Or.inl hs) P.source.standard.line (deck_rep z) hn).1,
    ite_eq_left hs]

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] (π : A.G →* (E →L[ℂ] E))

theorem average : P.deckAverage π z = projection π := by
  ext x
  rw [P.deckAverage_apply]
  by_cases hn : z.k.val = 1
  · have hk : z.k = 1 := Subtype.ext hn
    have he : ¬∃ g : A.G, Sign g := by
      rintro ⟨g,_,hg,hg'⟩
      let k : A.native.K := ⟨g,ker_compact hg⟩
      have hy : A.native.cover.proj k.val = 1 := by
        apply A.matrix.rep.injective
        rw [map_one]
        exact hg
      exact hg' (congrArg Subtype.val ((z.cases k hy).elim id (fun e ↦ e.trans hk)))
    rw [projection_trivial π he,hk,map_one,Subgroup.coe_one,map_one,one_apply_eq_self,
      one_smul,← two_smul ℂ]
    exact inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0) x
  rw [projection_apply P.source π (deck_sign P z hn),character P z hn,neg_one_smul,
    sub_eq_add_neg]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
