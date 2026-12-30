import CombUnipotent.AC.PairedLifting

/-! # From compact invariants to symbols for the full isometry group -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module Howe
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E} (a : CCR B D)
  {G : Set (Module.End ℂ E)} (V : Submodule ℂ D)

variable [FiniteDimensional ℂ E] [Nontrivial D]
  (hB : B.Nondegenerate) (full : a.algebra = ⊤)
  (hg : ∀ g ∈ G, ∀ x y, B (g x) (g y) = B x y)
  {K : Set (Module.End ℂ E)} (hK : K ⊆ G)
  (q : QuadraticInvariants K) (hv : V ≤ a.piece 2)
  (hf : V ≤ (a.fixed G).toSubmodule) (hd : invariant K 2 ≤ V.map (a.symbol 2))

theorem restrict_invariant {K : Set (Module.End ℂ E)} (h : K ⊆ G) (n : ℕ) :
    invariant G n ≤ invariant K n :=
  fun _ hp ↦ ⟨hp.1,fun g hg ↦ hp.2 g (h hg)⟩

include hB full hg hK q hv hf hd in
/-- A lift of a compact invariant by fixed words of the full group
proves full invariance of the symbol, including at degree zero. -/
theorem same_invariants (n : ℕ) : invariant G n = invariant K n := by
  apply le_antisymm (restrict_invariant hK n)
  rcases Nat.even_or_odd n with ⟨i,rfl⟩|ho
  · rw [← two_mul]
    intro f h
    obtain ⟨x,hx,rfl⟩ := paired_span a V hv q hd i h
    exact a.invariant_symbol hB full hg (word_degree a V hv i hx) (word_fixed a V hf i hx)
  rw [q.2 n ho]
  exact bot_le

include hB full hg hK q hv hf hd in
theorem full_quadratics : QuadraticInvariants G := by
  have h := same_invariants a V hB full hg hK q hv hf hd
  exact ⟨fun i ↦ by rw [h,h,q.1],fun n ho ↦ (h n).trans (q.2 n ho)⟩

end BMSZ.AC.IdealTransfer
