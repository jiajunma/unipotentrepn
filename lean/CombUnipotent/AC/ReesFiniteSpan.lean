import Mathlib.RingTheory.Finiteness.Basic

/-! # A finite set of generators for a quotient with a new operator ring
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

theorem finite_from_span {B R : Type} [CommRing B] [Ring R]
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module B N]
    (q : M →+ N) (hq : Function.Surjective q)
    (ha : ∀ r : R, ∃ b : B, ∀ x : M, q (r • x) = b • q x)
    [Module.Finite R M] :
  Module.Finite B N := by
  classical
  obtain ⟨s, hsfin, hs⟩ :=
    Submodule.fg_def.mp (Module.Finite.fg_top (R := R) (M := M))
  let P : Submodule B N := Submodule.span B (q '' s)
  let U : Submodule R M :=
    { carrier := {x | q x ∈ P}
      zero_mem' := by
        change q (0 : M) ∈ P
        rw [map_zero q]
        exact P.zero_mem
      add_mem' := by
        intro x y hx hy
        change q x ∈ P at hx
        change q y ∈ P at hy
        change q (x + y) ∈ P
        rw [map_add q x y]
        exact P.add_mem hx hy
      smul_mem' := by
        intro r x hx
        change q x ∈ P at hx
        change q (r • x) ∈ P
        obtain ⟨b, hb⟩ := ha r
        rw [hb x]
        exact P.smul_mem b hx }
  have hsU : s ⊆ (U : Set M) := by
    intro x hx
    change q x ∈ Submodule.span B (q '' s)
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  have hUtop : U = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hs]
    exact Submodule.span_le.mpr hsU
  have hPtop : P = ⊤ := by
    refine le_antisymm le_top ?_
    intro y hy
    obtain ⟨x, hx⟩ := hq y
    have hxU : x ∈ U := by
      simp [hUtop]
    change q x ∈ P at hxU
    rw [← hx]
    exact hxU
  refine ⟨?_⟩
  rw [← hPtop]
  change (Submodule.span B (q '' s)).FG
  exact Submodule.fg_def.mpr ⟨q '' s, hsfin.image q, rfl⟩

end BMSZ.AC.Rees
