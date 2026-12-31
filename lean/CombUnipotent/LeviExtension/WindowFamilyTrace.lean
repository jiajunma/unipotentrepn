import CombUnipotent.LeviExtension.WindowExactTrace

/-! # Compute a compressed trace along an entire filtration of compatible exact sequences -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {ι : Type}
    {V E : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (b : ∀ i, E i →ₗ[ℂ] V i) (p : ∀ i, V i →ₗ[ℂ] E i)
    {W F : ℕ → Type} [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)] [∀ j, FiniteDimensional ℂ (F j)]
    (d : ∀ j, F j →ₗ[ℂ] W j) (s : ∀ j, W j →ₗ[ℂ] F j)
    (g : ∀ j, Module.End ℂ (W j)) (f : ∀ i, Module.End ℂ (V i))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Compute a compressed trace along an entire filtration of compatible exact sequences. -/
theorem window_family_trace (σ : ℕ → ι) (n : ℕ)
    (h0 : Subsingleton (F 0))
    (hp : ∀ i x, p i (b i x) = x) (hs : ∀ j, j ≤ n → ∀ x, s j (d j x) = x)
    (h : ∀ j, j < n →
      ∃ (l : W j →ₗ[ℂ] W (j+1)) (q : W (j+1) →ₗ[ℂ] V (σ j)),
        Function.Injective l ∧ Function.Surjective q ∧ LinearMap.ker q = LinearMap.range l ∧
        (∀ x, l (d j (s j x)) = d (j+1) (s (j+1) (l x))) ∧
        (∀ x, q (d (j+1) (s (j+1) x)) = b (σ j) (p (σ j) (q x))) ∧
        (∀ x, g (j+1) (l x) = l (g j x)) ∧ (∀ x, f (σ j) (q x) = q (g (j+1) x))) :
    LinearMap.trace ℂ (F n) ((s n).comp ((g n).comp (d n))) =
      ∑ j ∈ Finset.range n,
        LinearMap.trace ℂ (E (σ j)) ((p (σ j)).comp ((f (σ j)).comp (b (σ j)))) := by
  revert hs h
  induction n with
  | zero =>
      intro _ _
      letI := h0
      have heq : (s 0).comp ((g 0).comp (d 0)) = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
      simp [heq]
  | succ n ih =>
      intro hs h
      obtain ⟨l, q, hinj, hsurj, hker, hcompat1, hcompat2, hg, hf⟩ := h n (Nat.lt_succ_self n)
      have htrace := window_exact_trace
        (U := W n) (V := W (n + 1)) (E := F n) (F := F (n + 1)) (W := V (σ n)) (J := E (σ n))
        (b := d n) (p := s n) (c := d (n + 1)) (r := s (n + 1)) (i := l)
        (d := b (σ n)) (s := p (σ n)) (q := q)
        (hb := hs n (by omega)) (hc := hs (n + 1) (by omega)) (hd := hp (σ n))
        (hi := hcompat1) (hq := hcompat2) (he := hker) (hin := hinj) (hon := hsurj)
        (f := g n) (g := g (n + 1)) (k := f (σ n)) (hl := hg) (hr := hf)
      have ihn := ih (fun j hj => hs j (by omega)) (fun j hj => h j (by omega))
      rw [Finset.sum_range_succ, ← ihn]
      exact htrace

end BMSZ.Theory.LeviExtension.CompactBase
