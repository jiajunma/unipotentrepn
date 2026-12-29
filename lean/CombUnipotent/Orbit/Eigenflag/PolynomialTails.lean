import CombUnipotent.Orbit.Eigenflag.NegativeImage

/-! # The finite filtration of polynomial tails for the negative pencil -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {s : ℂ} {n : ℕ}

/-- Initial coefficients of length at most n which can be
continued to a polynomial negative eigenvector after imposing
the constant equation. -/
def tails (T H : Module.End ℂ V) : ℕ → Submodule ℂ V
  | 0 => ⊥
  | n+1 => ((tails T H n).map T).comap (H+1)

/-- The eventual space of polynomial tails. -/
def eventual (T H : Module.End ℂ V) := ⨆ n, tails T H n

/-- The special plane of the negative pencil. -/
def negative_limit (T H : Module.End ℂ V) := ker T ⊓ eventual T H

omit [FiniteDimensional ℂ V] in
theorem tails_mono (T H : Module.End ℂ V) : Monotone (tails T H) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => rw [tails]; exact bot_le
  | succ n ih =>
    change ((tails T H n).map T).comap (H+1) ≤ ((tails T H (n+1)).map T).comap (H+1)
    exact Submodule.comap_mono (Submodule.map_mono ih)

theorem stabilized (T H : Module.End ℂ V) :
    ∃ n, eventual T H = tails T H n ∧ tails T H (n+1) = tails T H n := by
  let g : ℕ →o Submodule ℂ V := ⟨tails T H,tails_mono T H⟩
  obtain ⟨n,h⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance g
  refine ⟨n,le_antisymm (iSup_le fun m ↦ ?_) (le_iSup _ n),(h _ n.le_succ).symm⟩
  rcases le_total m n with h'|h'
  · exact g.monotone h'
  · exact (h m h').ge

theorem eventual_eq (T H : Module.End ℂ V) :
    eventual T H = ((eventual T H).map T).comap (H+1) := by
  obtain ⟨n,h,e⟩ := stabilized T H
  rw [h]
  exact e.symm

end BMSZ.Orbit.Eigenflag
