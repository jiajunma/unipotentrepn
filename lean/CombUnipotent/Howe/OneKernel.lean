import CombUnipotent.Howe.OneParity

/-!
# The action of the source covering kernel

The Gaussian character on a metaplectic source is genuine against
an odd orthogonal target. The central element acts in the same
way on the whole Schrödinger model. At source dimension zero it is
the only possible nonidentity element.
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

theorem source_genuine : Genuine A.native.defining P.sourceOperators := by
  intro hm g hg hn u
  have hb : S.sig.kind = .B := by
    have hh := P.dual
    rw [hm] at hh
    cases h : S.sig.kind <;> rw [h] at hh <;> cases hh
  have hs (a : Point P.dim) : (P.ω.atPoint (1,g)).sym a = (P.ω.atPoint 1).sym a := by
    obtain ⟨x,t,rfl⟩ := point_surj a
    rw [P.model.implements,P.model.implements]
    simp only [Prod.fst_one,Prod.snd_one,hg,map_one]
  obtain ⟨c,_,hc⟩ := (P.ω.atPoint (1,g)).projective (P.ω.atPoint 1) hs
  have h := (P.ω.atPoint (1,g)).value_smul _ hc
  have hi : (P.ω.atPoint 1).value = 1 := by rw [Implementer.value,P.ω.one,Heisenberg.unit]
  rw [hi,mul_one] at h
  have hv := P.normalized.value (ker_compact (map_one S.native.defining.data.rep)) (ker_compact hg)
  rw [zeta,P.target.standard.line.one,one_zpow,one_mul,
    (Fock.metaplectic_sign hm (Or.inl hb) P.source.standard.line hg hn).1,
    ite_eq_left hb,Oscillator.vacuum_eq] at hv
  change (P.ω.atPoint (1,g)).op u = _
  rw [hc,h.symm.trans hv,P.ω.one,neg_one_smul]

variable (hz : A.sig.dim = 0) (hπ : Genuine A.native.defining π)
include hz hπ

theorem zero_diagonal (g : A.G) (z : CompletedTensor E (Model P.dim)) :
    P.diagonalSource π g z = z := by
  by_cases hg : g = 1
  · rw [hg,map_one];rfl
  have hm : A.sig.kind = .M := by
    by_contra h
    exact hg (P.source.linear h ((zero_kernel hz g).trans (map_one _).symm))
  have hk := zero_defining hz g
  suffices e : P.diagonalSource π g = ContinuousLinearMap.id ℂ _ from DFunLike.congr_fun e z
  apply CompletedTensor.ext
  intro x u
  rw [diagonal_pure,hπ hm g hk hg]
  change CompletedTensor.pure (-x) (P.sourceOperators g u) = CompletedTensor.pure x u
  rw [P.source_genuine hm g hk hg,map_neg,map_neg,LinearMap.neg_apply,neg_neg]

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
