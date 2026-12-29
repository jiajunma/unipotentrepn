import CombUnipotent.LeviExtension.LatticePieces

/-! # Clearing powers on finitely generated collections of compact types -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

namespace ParameterLattice

variable (L : ParameterLattice M) {R : Type} [Ring R] [Module R X]

/-- Finite generation of one compact block over the coefficient ring
suffices to pass from individual denominators to a block denominator. -/
theorem clear_block (U : Submodule R X) (hu : U.FG)
    (ha : ∀ (r : R) x, x ∈ L.A → r • x ∈ L.A)
    (hz : ∀ (r : R) x, L.z (r • x) = r • L.z x)
    (full : ∀ x ∈ U, ∃ n : ℕ, (L.z ^ n) x ∈ L.A) :
    ∃ n : ℕ, ∀ x ∈ U, (L.z ^ n) x ∈ L.A := by
  have hs (n : ℕ) (r : R) (x : X) : (L.z ^ n) (r • x) = r • (L.z ^ n) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply,
        LinearMap.comp_apply,ih,hz]
  let f : ℕ →o Submodule R X :=
    { toFun := fun n ↦
        { carrier := {x | x ∈ U ∧ (L.z ^ n) x ∈ L.A}
          add_mem' := by
            intro x y hx hy
            refine ⟨U.add_mem hx.1 hy.1,?_⟩
            rw [map_add]
            exact L.A.add_mem hx.2 hy.2
          zero_mem' := ⟨U.zero_mem,by rw [map_zero]; exact L.A.zero_mem⟩
          smul_mem' := by
            intro r x hx
            refine ⟨U.smul_mem r hx.1,?_⟩
            rw [hs]
            exact ha r _ hx.2 }
      monotone' := fun _ _ he _ hx ↦ ⟨hx.1,L.clear_mono he hx.2⟩ }
  have eq : iSup f = U := by
    refine le_antisymm (iSup_le fun _ _ hx ↦ hx.1) ?_
    intro x hx
    obtain ⟨n,hn⟩ := full x hx
    exact (le_iSup f n) (show x ∈ f n from ⟨hx,hn⟩)
  obtain ⟨n,hn⟩ := hu.stabilizes_of_iSup_eq f eq
  exact ⟨n,fun _ hx ↦ (hn.le hx).2⟩

theorem pieces_of_blocks
    (ha : ∀ (r : R) x, x ∈ L.A → r • x ∈ L.A)
    (hz : ∀ (r : R) x, L.z (r • x) = r • L.z x)
    (blocks : ∀ x, ∃ (P : End ℂ X) (U : Submodule R X), P x = x ∧
      Commute P L.z ∧ (∀ y ∈ L.A, P y ∈ L.A) ∧ (∀ y, P y ∈ U) ∧ U.FG ∧
      ∀ y ∈ U, ∃ n : ℕ, (L.z ^ n) y ∈ L.A) : L.Pieces := by
  intro x
  obtain ⟨P,U,hx,hp,hs,hi,hu,hf⟩ := blocks x
  obtain ⟨b,hb⟩ := L.clear_block U hu ha hz hf
  exact ⟨P,b,hx,hp,hs,fun y ↦ hb _ (hi y)⟩

end ParameterLattice
end BMSZ.Theory.LeviExtension
