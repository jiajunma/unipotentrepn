import CombUnipotent.AC.PairedSymbols

/-! # A strict lift of an invariant Weyl operator in the given degree -/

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
  (q : QuadraticInvariants G)
  (h1 : 1 ≤ V) (hv : V ≤ a.piece 2)
  (hf : V ≤ (a.fixed G).toSubmodule) (hd : invariant G 2 ≤ V.map (a.symbol 2))

include hB full hg q hv hd in
theorem leading_lift {n : ℕ} {x : D} (hx : x ∈ a.piece n) (fx : x ∈ a.fixed G) :
    ∃ y ∈ V^(n/2), a.symbol n y = a.symbol n x := by
  have hi := a.invariant_symbol hB full hg hx fx
  rcases Nat.even_or_odd n with ⟨m,rfl⟩|ho
  · rw [← two_mul] at hi ⊢
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact paired_span a V hv q hd m hi
  rw [q.2 n ho,Submodule.mem_bot] at hi
  exact ⟨0,Submodule.zero_mem _,(map_zero _).trans hi.symm⟩

include hB full hg q h1 hv hf hd in
theorem fixed_lift {n : ℕ} {x : D} (hx : x ∈ a.piece n) (fx : x ∈ a.fixed G) :
    x ∈ V^(n/2) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨c,rfl⟩ := a.constant hx
    exact (V^(0/2)).smul_mem c (Submodule.one_le.mp (one_le_pow₀ h1))
  | succ n ih =>
    obtain ⟨y,hy,ey⟩ := leading_lift a V hB full hg q hv hd hx fx
    have wy := word_fixed a V hf _ hy
    have dy := a.increasing (show 2*((n+1)/2) ≤ n+1 by omega) (word_degree a V hv _ hy)
    have hs := (a.symbol_iff hB (Submodule.sub_mem _ hx dy)).mp (by rw [map_sub,ey,sub_self])
    have hw := ih hs ((a.fixed G).sub_mem fx wy)
    have hu : x-y ∈ V^((n+1)/2) := pow_le_pow_right₀ h1 (by omega : n/2 ≤ (n+1)/2) hw
    simpa only [sub_add_cancel] using Submodule.add_mem _ hu hy

include hB full hg q h1 hv hf hd in
theorem fixed_piece (n : ℕ) : a.piece n ⊓ (a.fixed G).toSubmodule = V^(n/2) := by
  apply le_antisymm
  · exact fun _ h ↦ fixed_lift a V hB full hg q h1 hv hf hd h.1 h.2
  exact le_inf ((word_degree a V hv _).trans (a.increasing (by omega))) (word_fixed a V hf _)

end BMSZ.AC.IdealTransfer
