import CombUnipotent.Howe.WeylInvariants

/-! # Word lengths of invariant Weyl symbols -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module Howe
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E} (a : CCR B D)
  {G : Set (Module.End ℂ E)} (V : Submodule ℂ D)

/-- Powers are taken before applying the symbol. The degree in the
Weyl algebra is twice the length in the quadratic generators. -/
def paired [Nontrivial D] (i : ℕ) : Submodule ℂ (E → ℂ) := (V^i).map (a.symbol (2*i))

theorem word_degree (hv : V ≤ a.piece 2) (i : ℕ) : V^i ≤ a.piece (2*i) := by
  induction i with
  | zero =>
    rw [pow_zero]
    exact Submodule.one_le.mpr (a.unit_mem _)
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact Submodule.mul_le.mpr fun _ hu _ hw ↦ a.product (ih hu) (hv hw)

theorem word_fixed (hf : V ≤ (a.fixed G).toSubmodule) (i : ℕ) :
    V^i ≤ (a.fixed G).toSubmodule := by
  induction i with
  | zero =>
    rw [pow_zero]
    exact Submodule.one_le.mpr (a.fixed G).one_mem
  | succ n ih =>
    rw [pow_succ]
    exact Submodule.mul_le.mpr fun _ hu _ hw ↦ (a.fixed G).mul_mem (ih hu) (hf hw)

variable [Nontrivial D]

theorem paired_mul (hv : V ≤ a.piece 2) (i j : ℕ) :
    paired a V i * paired a V j ≤ paired a V (i+j) := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv',rfl⟩
  rw [paired,pow_add,Nat.mul_add]
  exact ⟨u*v,Submodule.mul_mem_mul hu hv',
    a.symbol_mul (word_degree a V hv i hu) (word_degree a V hv j hv')⟩

theorem paired_span (hv : V ≤ a.piece 2) (q : QuadraticInvariants G)
    (hd : invariant G 2 ≤ V.map (a.symbol 2)) (i : ℕ) :
    invariant G (2*i) ≤ paired a V i := by
  rw [q.1]
  induction i with
  | zero =>
    rw [pow_zero,paired,pow_zero,Nat.mul_zero]
    exact Submodule.one_le.mpr ⟨1,Submodule.one_le.mp (le_refl 1),a.symbol_one⟩
  | succ n ih =>
    rw [pow_succ]
    have he : invariant G 2 ≤ paired a V 1 := by rw [paired,pow_one,Nat.mul_one]; exact hd
    exact (mul_le_mul' ih he).trans (paired_mul a V hv n 1)

end BMSZ.AC.IdealTransfer
