import CombUnipotent.AC.SchurShift

/-! # Central characters on the whole centre of an enveloping algebra -/

noncomputable section
namespace BMSZ.AC.ClassicalOrbit
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

def CentralScalars (D : LieData) : Prop :=
  ∀ (M : Fibre D.U), M.Simple →
    ∃ χ : TypeAPacket.Character D.U,
      (∀ z : Subalgebra.center ℂ D.U, M.d z.val = algebraMap ℂ (End ℂ M.V) (χ z)) ∧
      PrimitiveAt χ M.ann

theorem character {R : Type} [Ring R] [Algebra ℂ R] (B : Filtered R)
    {M : Fibre R} (hs : M.Simple) :
    ∃ χ : TypeAPacket.Character R,
      ∀ z : Subalgebra.center ℂ R, M.d z.val = algebraMap ℂ (End ℂ M.V) (χ z) := by
  have := hs.1
  have hj := FaithfulSMul.algebraMap_injective ℂ (End ℂ M.V)
  choose f hf using scalar_center B hs
  let χ : TypeAPacket.Character R :=
    { toFun := f
      map_one' := hj (by rw [← hf,Subalgebra.coe_one,map_one,map_one])
      map_zero' := hj (by rw [← hf,Subalgebra.coe_zero,map_zero,map_zero])
      map_add' := fun z w ↦ hj (by
        rw [map_add,← hf,← hf,← hf,Subalgebra.coe_add,map_add])
      map_mul' := fun z w ↦ hj (by
        rw [map_mul,← hf,← hf,← hf,Subalgebra.coe_mul,map_mul])
      commutes' := fun c ↦ hj (by
        rw [← hf,Subalgebra.coe_algebraMap,AlgHom.commutes,Algebra.algebraMap_self_apply]) }
  exact ⟨χ,hf⟩

/-- Issue 203. No action of a group on the simple module is required. -/
theorem central (D : LieData) : CentralScalars D := by
  intro M hs
  obtain ⟨χ,hχ⟩ := character (AV.enveloping D.L).filt hs
  refine ⟨χ,hχ,?_,M,hs,rfl⟩
  intro z hz
  apply mem.mpr
  intro x
  rw [hχ,hz,map_zero]
  rfl

end BMSZ.AC.ClassicalOrbit
