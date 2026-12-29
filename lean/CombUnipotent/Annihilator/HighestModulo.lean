import CombUnipotent.Annihilator.StableHighest
import Mathlib.RingTheory.FiniteLength

/-! # Highest vectors modulo an invariant submodule -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D}
variable {X : Type} [AddCommGroup X] [Module ℂ X] [Module D.U X] [tower : IsScalarTower ℂ D.U X]
namespace Flag.Roots
variable (R : B.Roots)

/-- Keep the lift in the original finite Borel-stable space. -/
theorem highest_modulo (N : Submodule D.U X) (W : Submodule ℂ X)
    (hs : B.BorelStable (differentiated D.U X) W)
    (hf : FiniteDimensional ℂ W) (hn : ¬ W ≤ N.restrictScalars ℂ) :
    ∃ (μ : B.Weight) (x : X), x ∈ W ∧ x ∉ N ∧
      R.relations μ ≤ PBW.relations (differentiated D.U (X ⧸ N)) (N.mkQ x) := by
  let q := N.mkQ.restrictScalars ℂ
  have hq : W.map q ≠ ⊥ := by
    intro he
    apply hn
    intro x hx
    have hz : q x = 0 := (Submodule.mem_bot (R := ℂ)).mp (he.le (Submodule.mem_map_of_mem hx))
    exact (Submodule.Quotient.mk_eq_zero N).mp hz
  have ht : B.BorelStable (differentiated D.U (X ⧸ N)) (W.map q) := by
    rintro H _ ⟨x,hx,rfl⟩
    exact ⟨D.gen H.val • x,hs H x hx,N.mkQ.map_smul _ _⟩
  have : FiniteDimensional ℂ (W.map q) :=
    Module.Finite.of_fg ((Module.Finite.iff_fg.mp hf).map q)
  obtain ⟨μ,_,⟨x,hx,rfl⟩,hne,hr⟩ := ht.highest this hq R
  exact ⟨μ,x,hx,fun h ↦ hne ((Submodule.Quotient.mk_eq_zero N).mpr h),hr⟩

include tower in
theorem highest_interval (hf : B.LocallyFinite (differentiated D.U X))
    {U V : Submodule D.U X} (h : U < V) :
    ∃ (μ : B.Weight) (x : X), x ∈ V ∧ x ∉ U ∧
      R.relations μ ≤ PBW.relations (differentiated D.U (X ⧸ U)) (U.mkQ x) := by
  obtain ⟨v,hv,hv'⟩ : ∃ v ∈ V, v ∉ U := by
    by_contra! H
    exact h.not_ge (fun x hx ↦ H x hx)
  obtain ⟨W,hw,hx,hs⟩ := hf v
  let S := W ⊓ V.restrictScalars ℂ
  have hfd : FiniteDimensional ℂ W := Module.Finite.of_fg hw
  have hd := Submodule.finiteDimensional_of_le (show S ≤ W from inf_le_left)
  have hS : B.BorelStable (differentiated D.U X) S :=
    fun H x h ↦ ⟨hs H x h.1, V.smul_mem (D.gen H.val) h.2⟩
  have hn : ¬ S ≤ U.restrictScalars ℂ := fun e ↦ hv' (e (show v ∈ S from ⟨hx,hv⟩))
  obtain ⟨μ,x,hm,hne,hr⟩ := R.highest_modulo (tower := tower) U S hS hd hn
  exact ⟨μ,x,hm.2,hne,hr⟩

end Flag.Roots
end BMSZ.Counting.Continuation.AV
