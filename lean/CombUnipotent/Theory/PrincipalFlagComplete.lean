import CombUnipotent.Theory.PrincipalFlagStabilizer

/-! # The isotropic steps have dimensions one through the split rank -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n r : ℕ} {b : DualPart}
variable {D : Model C G} {F : Frame C n} {e : Fin n ≃ Slots b}
open FineMatrix (toCoord)

def initial (e : Fin n ≃ Slots b) (j : Slots b) :
    cut e j ≃ₗ[ℂ] ({i : Fin n // slot (e i) ≤ slot j} → ℂ) where
  toFun x i := x.val i.val
  invFun f := ⟨fun i ↦ if hi : slot (e i) ≤ slot j then f ⟨i,hi⟩ else 0,
    fun i hi ↦ dite_eq_right (not_le.mpr hi)⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    dsimp only
    split
    · rfl
    exact (x.property i (lt_of_not_ge ‹_›)).symm
  right_inv f := by
    funext i
    exact dite_eq_left i.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimension (F : Frame C n) (e : Fin n ≃ Slots b) (j : Slots b) :
    Module.finrank ℂ (level F e j) = Fintype.card {i : Fin n // slot (e i) ≤ slot j} := by
  let u := Submodule.equivMapOfInjective F.inl (Function.LeftInverse.injective F.section_) (cut e j)
  exact (u.symm.trans (initial e j)).finrank_eq.trans (Module.finrank_pi ℂ)

theorem complete (F : Frame C n) (e : Fin n ≃ Slots b) :
    ∃ p : Fin n ≃ Slots b,
      (∀ i j, slot (p i) ≤ slot (p j) ↔ i ≤ j) ∧
      (∀ i, Module.finrank ℂ (level F e (p i)) = i.val + 1) := by
  let : LinearOrder (Slots b) := LinearOrder.lift' slot slot_injective
  let p := Fintype.orderIsoFinOfCardEq (Slots b)
    ((Fintype.card_congr e.symm).trans (Fintype.card_fin n))
  refine ⟨p.toEquiv,fun _ _ ↦ p.le_iff_le,fun i ↦ ?_⟩
  rw [dimension]
  let q := p.toEquiv.trans e.symm
  have he (j : Fin n) : j.val < i.val + 1 ↔ slot (e (q j)) ≤ slot (p.toEquiv i) := by
    rw [show e (q j) = p j from e.apply_symm_apply _]
    exact Nat.lt_succ_iff.trans p.le_iff_le.symm
  exact (Fintype.card_congr (Equiv.subtypeEquiv q he)).symm.trans
    (Fintype.card_fin_lt_of_le i.isLt)

end BMSZ.Theory.PrincipalFlag
