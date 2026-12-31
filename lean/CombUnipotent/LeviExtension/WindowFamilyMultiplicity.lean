import CombUnipotent.LeviExtension.WindowFamilyFormula
import CombUnipotent.LeviExtension.WindowWordMultiplicity

/-! # Equality of compressed traces on ordered products determines all multiplicities of two filtrations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A]
    {V E : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, Module A (V i)] [∀ i, IsScalarTower ℂ A (V i)]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    [∀ i, IsSimpleModule A (V i)] [∀ i, Nontrivial (E i)]
    (b : ∀ i, E i →ₗ[ℂ] V i) (p : ∀ i, V i →ₗ[ℂ] E i)
    {K : Type} [Group K] (U : Subalgebra ℂ A) (r : K →* A)
    {W F : Bool → ℕ → Type}
    [∀ t j, AddCommGroup (W t j)] [∀ t j, Module ℂ (W t j)]
    [∀ t j, Module A (W t j)] [∀ t j, IsScalarTower ℂ A (W t j)]
    [∀ t j, AddCommGroup (F t j)] [∀ t j, Module ℂ (F t j)]
    [∀ t j, FiniteDimensional ℂ (F t j)]
    (d : ∀ t j, F t j →ₗ[ℂ] W t j) (s : ∀ t j, W t j →ₗ[ℂ] F t j)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Equality of compressed traces on ordered products determines all multiplicities of two filtrations. -/
theorem window_family_multiplicity
    (h : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[A] V j))
    (hp : ∀ i x, p i (b i x) = x)
    (hc : ∀ k : K, ∀ u : U, r k * (u : A) * r k⁻¹ ∈ U)
    (hg : Algebra.adjoin ℂ ((U : Set A) ∪ Set.range r) = ⊤)
    (σ : Bool → ℕ → ι) (n : Bool → ℕ)
    (h0 : ∀ t, Subsingleton (F t 0))
    (hs : ∀ t j, j ≤ n t → ∀ x, s t j (d t j x) = x)
    (he : ∀ t j, j < n t →
      ∃ (l : W t j →ₗ[ℂ] W t (j+1)) (q : W t (j+1) →ₗ[ℂ] V (σ t j)),
        Function.Injective l ∧ Function.Surjective q ∧ LinearMap.ker q = LinearMap.range l ∧
        (∀ x, l (d t j (s t j x)) = d t (j+1) (s t (j+1) (l x))) ∧
        (∀ x, q (d t (j+1) (s t (j+1) x)) = b (σ t j) (p (σ t j) (q x))) ∧
        (∀ (a : A) x, a • l x = l (a • x)) ∧ (∀ (a : A) x, a • q x = q (a • x)))
    (ht : ∀ (u : U) (k : K),
      let a := (u : A) * r k
      let τ := fun t ↦ LinearMap.trace ℂ (F t (n t))
        ((s t (n t)).comp ((Algebra.lsmul ℂ ℂ (W t (n t)) a).comp (d t (n t))))
      τ false = τ true) :
    (fun i ↦ ∑ j ∈ Finset.range (n false), if σ false j = i then (1 : ℕ) else 0) =
    (fun i ↦ ∑ j ∈ Finset.range (n true), if σ true j = i then (1 : ℕ) else 0) := by
  apply window_word_multiplicity b p U r h hp hc hg
  intro u k
  have hform (t : Bool) :
      LinearMap.trace ℂ (F t (n t))
          ((s t (n t)).comp
            ((Algebra.lsmul ℂ ℂ (W t (n t)) ((u : A) * r k)).comp
              (d t (n t)))) =
        ∑ i, ((∑ j ∈ Finset.range (n t),
          if σ t j = i then (1 : ℕ) else 0 : ℕ) : ℂ) *
          LinearMap.trace ℂ (E i)
            ((p i).comp
              ((Algebra.lsmul ℂ ℂ (V i) ((u : A) * r k)).comp (b i))) := by
    apply window_family_formula b p (d t) (s t)
      (fun j ↦ Algebra.lsmul ℂ ℂ (W t j) ((u : A) * r k))
      (fun i ↦ Algebra.lsmul ℂ ℂ (V i) ((u : A) * r k))
      (σ t) (n t) (h0 t) hp (hs t)
    intro j hj
    obtain ⟨l, q, hl, hq, hker, hds, hqd, hlA, hqA⟩ := he t j hj
    refine ⟨l, q, hl, hq, hker, hds, hqd, ?_, ?_⟩
    · intro x
      exact hlA ((u : A) * r k) x
    · intro x
      exact hqA ((u : A) * r k) x
  have hτ := ht u k
  dsimp only at hτ
  rw [hform false, hform true] at hτ
  simpa using hτ

end BMSZ.Theory.LeviExtension.CompactBase
