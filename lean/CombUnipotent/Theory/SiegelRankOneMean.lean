import CombUnipotent.Theory.SiegelRankOneGlobalization

/-! # Passage from the algebraic kernel to the closed zero-mean space -/

noncomputable section

namespace BMSZ.Theory.SiegelRankOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open QuotientDual StarExact.IntegralTests
variable {K G : Type} {ι : K → G} {χ : K → ℂ}
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {ρ : G → Y →L[ℂ] Y}
variable {I : Type} {X : I → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] [∀ i, TopologicalSpace (X i)]
  {π : ∀ i, G → X i →L[ℂ] X i} (C : ∀ i, Core ι χ (π i)) (D : Core ι χ ρ)
variable [T2Space Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℂ Y]
  (L : Y →L[ℂ] ℂ)

omit [T2Space Y] in
theorem kernel (F : (∀ i, X i) →L[ℂ] Y) (hc : IsClosed (F.range : Set Y))
    (f : (∀ i, (C i).V) →ₗ[ℂ] D.V) (hf : ∀ v, F (embed C v) = (f v).val)
    (he : (D.restrict L).ker = f.range)
    (u : D.V) (hu : D.restrict L u = 1) : L.ker = F.range := by
  apply le_antisymm
  · let p := fun y : Y ↦ y - L y • u.val
    have hp : Continuous p := continuous_id.sub (L.continuous.smul continuous_const)
    have hr (y : D.V) : p y.val ∈ F.range := by
      have hy : y - D.restrict L y • u ∈ (D.restrict L).ker := by
        rw [LinearMap.mem_ker,map_sub,map_smul,hu,smul_eq_mul,mul_one,sub_self]
      rw [he] at hy
      obtain ⟨v,hv⟩ := hy
      exact ⟨embed C v,(hf v).trans (congrArg Subtype.val hv)⟩
    intro x hx
    have hz : p x ∈ F.range := by
      apply closure_minimal _ (hc.preimage hp) (D.dense x)
      rintro _ ⟨v,rfl⟩
      exact hr v
    change L x = 0 at hx
    simpa [p,hx] using hz
  · rintro _ ⟨x,rfl⟩
    have ht : F x ∈ L.ker := by
      apply closure_minimal _ (L.isClosed_ker.preimage F.continuous) (embed_dense C x)
      rintro _ ⟨v,rfl⟩
      change F (embed C v) ∈ L.ker
      rw [hf]
      change f v ∈ (D.restrict L).ker
      rw [he]
      exact LinearMap.mem_range_self f v
    exact ht

variable [Fintype I]

theorem global_exact (h : Globalization C D) (hc : D.alg.Circle)
    (ht : D.alg.Thin) (hi : ∀ g y, L (ρ g y) = L y) (ho : Function.Surjective L)
    {d : I → Bool} (hd : Function.Bijective d)
    {v : ∀ i, (C i).V} (e : ∀ i, (C i).alg.Extremal (d i) (v i))
    (s : ∀ i, (C i).alg.Simple) :
    ∃ F : (∀ i, X i) →L[ℂ] Y, Function.Injective F ∧ Equivariant π ρ F ∧ L.ker = F.range := by
  have ha := D.annihilates L hi
  have hn := D.restrict_nonzero L ho
  obtain ⟨f,hf,hj,hk⟩ := Algebra.exact hc _ ha hn ht e s hd
  obtain ⟨u,_,hu⟩ := Algebra.unit hc _ ha hn
  obtain ⟨F,hF,hJ,hC,hB⟩ := h.lift hf hj
  exact ⟨F,hJ,hF,kernel C D L F hC f hB hk u hu⟩

end BMSZ.Theory.SiegelRankOne
