import CombUnipotent.LeviExtension.WindowFamilyTrace
import CombUnipotent.LeviExtension.WindowFactorSum

/-! # Express the projected trace by integer counts of the quotient models -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {V E : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (b : ∀ i, E i →ₗ[ℂ] V i) (p : ∀ i, V i →ₗ[ℂ] E i)
    {W F : ℕ → Type} [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)] [∀ j, FiniteDimensional ℂ (F j)]
    (d : ∀ j, F j →ₗ[ℂ] W j) (s : ∀ j, W j →ₗ[ℂ] F j)
    (g : ∀ j, Module.End ℂ (W j)) (f : ∀ i, Module.End ℂ (V i))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Express the projected trace by integer counts of the quotient models. -/
theorem window_family_formula (σ : ℕ → ι) (n : ℕ)
    (h0 : Subsingleton (F 0))
    (hp : ∀ i x, p i (b i x) = x) (hs : ∀ j, j ≤ n → ∀ x, s j (d j x) = x)
    (h : ∀ j, j < n →
      ∃ (l : W j →ₗ[ℂ] W (j+1)) (q : W (j+1) →ₗ[ℂ] V (σ j)),
        Function.Injective l ∧ Function.Surjective q ∧ LinearMap.ker q = LinearMap.range l ∧
        (∀ x, l (d j (s j x)) = d (j+1) (s (j+1) (l x))) ∧
        (∀ x, q (d (j+1) (s (j+1) x)) = b (σ j) (p (σ j) (q x))) ∧
        (∀ x, g (j+1) (l x) = l (g j x)) ∧ (∀ x, f (σ j) (q x) = q (g (j+1) x))) :
    LinearMap.trace ℂ (F n) ((s n).comp ((g n).comp (d n))) =
      ∑ i, ((∑ j ∈ Finset.range n, if σ j = i then (1 : ℕ) else 0 : ℕ) : ℂ) *
        LinearMap.trace ℂ (E i) ((p i).comp ((f i).comp (b i))) := by
  rw [window_family_trace b p d s g f σ n h0 hp hs h]
  exact window_factor_sum σ (fun i ↦ LinearMap.trace ℂ (E i) ((p i).comp ((f i).comp (b i)))) n

end BMSZ.Theory.LeviExtension.CompactBase
