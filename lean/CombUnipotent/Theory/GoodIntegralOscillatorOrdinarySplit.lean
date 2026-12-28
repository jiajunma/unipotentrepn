import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryPlane

/-! # A real Siegel frame before choosing any oscillator or quotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Split
open Module Real RootDensity
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {s : Signature} (H : Polar.Seed C s)

theorem disjoint : Disjoint (plane H 1) (plane H (-1)) := by
  apply disjoint_iff.mpr
  apply le_bot_iff.mp
  intro x hx
  have hp : x ∈ plane H 1 := hx.1
  have hm : x ∈ plane H (-1) := hx.2
  rw [plane,Module.End.mem_eigenspace_iff] at hp hm
  rw [Submodule.mem_bot]
  by_contra hn
  have he := smul_left_injective ℂ hn (hp.symm.trans hm)
  exact (by norm_num : (1 : ℝ) ≠ -1) (Real.exp_injective (Complex.ofReal_injective he))

theorem spans (hz : s.zeroWeights = 0) :
    Codisjoint (plane H 1) (plane H (-1)) := by
  apply codisjoint_iff.mpr
  apply top_unique
  rw [← H.D.b.span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have ht : H.weight 1 i = Real.exp 1 ∨ H.weight 1 i = Real.exp (-1) := by
    unfold Polar.Seed.weight
    rcases H.spectrum.enum i with ⟨j,k,(_|_)⟩|j
    · exact Or.inr rfl
    · exact Or.inl rfl
    have hi := j.isLt
    omega
  rcases ht with he|he
  · apply (show plane H 1 ≤ plane H 1 ⊔ plane H (-1) from le_sup_left)
    rw [plane,Module.End.mem_eigenspace_iff,H.scale_basis,he]
  apply (show plane H (-1) ≤ plane H 1 ⊔ plane H (-1) from le_sup_right)
  rw [plane,Module.End.mem_eigenspace_iff,H.scale_basis,he]

def frame (hz : s.zeroWeights = 0) : SiegelSeed.Frame C where
  X := plane H 1
  stable := stable H 1
  null := null H
  split := by rw [opposite]; exact ⟨disjoint H,spans H hz⟩

theorem zero_weights {t : Signature} (h : Appearing s t) : t.zeroWeights = 0 := by
  have hq := h.split
  have hk := h.kind
  have hd := ActualMargins.dim_parity s
  rcases h.rank with he|⟨he,hh⟩
  · cases hs : s.kind <;>
      simp [hs,ActualMargins.half,Kind.dual] at hk hd he <;>
      simp [Signature.zeroWeights,Signature.rank,Signature.dim,Signature.copies,hk,hq] <;> omega
  simp [he,Kind.dual] at hk hd
  simp [Signature.zeroWeights,Signature.rank,Signature.dim,Signature.copies,hk,hq]
  omega

def actual {S R : ClassicalGroup} (h : Appearing S.sig R.sig) : SiegelSeed.Frame R.space :=
  frame R.native.matched.seed (zero_weights h)

end Split
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
