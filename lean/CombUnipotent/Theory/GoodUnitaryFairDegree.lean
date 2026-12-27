import CombUnipotent.Theory.GoodUnitaryFairRadical

/-! # The cohomological degree and the noncompact half of the nilradical -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

namespace Blocks
variable {pq : Signs} (B : Blocks pq)

/-- The compact and noncompact coordinates correspond to true and false. -/
def compact (p : B.DualAxes) : Bool := p.2.1.isLeft == p.2.2.isLeft

abbrev Roots (b : Bool) := {p : B.DualAxes // B.compact p = b}

def degree : ℕ :=
  ∑ a : B.Pairs, ((B.part a.val.1).1 * (B.part a.val.2).1 +
    (B.part a.val.1).2 * (B.part a.val.2).2)

def mixed : ℕ :=
  ∑ a : B.Pairs, ((B.part a.val.1).1 * (B.part a.val.2).2 +
    (B.part a.val.1).2 * (B.part a.val.2).1)

theorem roots_card (b : Bool) :
    Fintype.card (B.Roots b) = if b then B.degree else B.mixed := by
  rw [← Nat.cast_id (Fintype.card (B.Roots b)),Fintype.card_subtype,← Finset.sum_boole,Fintype.sum_sigma]
  cases b
  · apply Finset.sum_congr rfl
    intro a _
    simp only [Fintype.sum_prod_type,Fintype.sum_sum_type]
    simp [compact,AxisAt,tag,Covariant.Signature.Axis]
  · apply Finset.sum_congr rfl
    intro a _
    simp only [Fintype.sum_prod_type,Fintype.sum_sum_type]
    simp [compact,AxisAt,tag,Covariant.Signature.Axis]

def eigenspace (b : Bool) : Submodule ℂ (B.band 1) where
  carrier := {X | ∀ p, B.compact p ≠ b → B.vector X p = 0}
  zero_mem' _ _ := by simp
  add_mem' hx hy p hp := by rw [map_add,Pi.add_apply,hx p hp,hy p hp,zero_add]
  smul_mem' z _ hx p hp := by rw [map_smul,Pi.smul_apply,hx p hp,smul_zero]

def eigenEquiv (b : Bool) : B.eigenspace b ≃ₗ[ℂ] (B.Roots b → ℂ) where
  toFun X p := B.vector X.val p.val
  map_add' X Y := by ext p; simp
  map_smul' c X := by ext p; simp
  invFun v := ⟨B.vector.symm (fun p ↦ if h : B.compact p = b then v ⟨p,h⟩ else 0),by
    intro p hp
    rw [LinearEquiv.apply_symm_apply,dite_eq_right hp]⟩
  left_inv X := by
    apply Subtype.ext
    apply B.vector.injective
    simp only [LinearEquiv.apply_symm_apply]
    funext p
    split
    · rfl
    · exact (X.property p ‹_›).symm
  right_inv v := by
    funext p
    simp only [LinearEquiv.apply_symm_apply,p.property,↓reduceDIte]

theorem eigen_dimension (b : Bool) :
    Module.finrank ℂ (B.eigenspace b) = if b then B.degree else B.mixed := by
  rw [(B.eigenEquiv b).finrank_eq,Module.finrank_pi,B.roots_card]


theorem eigen_coordinate (b : Bool) (p : B.DualAxes) (c : ℂ) :
    (B.compact p ≠ b → c = 0) ↔
      Covariant.sign p.2.1 * c * Covariant.sign p.2.2 = if b then c else -c := by
  have hg : c = -c ↔ c = 0 := by
    constructor
    · intro h
      linear_combination h / 2
    · intro h
      rw [h,neg_zero]
  have hh : -c = c ↔ c = 0 := eq_comm.trans hg
  rcases p with ⟨a,i,j⟩
  cases b <;> cases i <;> cases j <;> simp [compact,Covariant.sign,hg,hh]

theorem eigen_iff (b : Bool) (X : B.band 1) :
    X ∈ B.eigenspace b ↔ B.cartan X.val = if b then X.val else -X.val := by
  let Y : B.band 1 := ⟨B.cartan X.val,B.stable X.property⟩
  have he : B.cartan X.val = (if b then X.val else -X.val) ↔
      B.vector Y = B.vector (if b then X else -X) := by
    rw [B.vector.injective.eq_iff,← Subtype.val_inj]
    cases b <;> rfl
  rw [he,funext_iff]
  apply forall_congr'
  intro p
  rw [B.eigen_coordinate]
  have h (Z : B.band 1) : B.vector Z p =
      Z.val ⟨p.1.val.1,p.2.1⟩ ⟨p.1.val.2,p.2.2⟩ := rfl
  rw [h Y]
  dsimp only [Y]
  rw [B.cartan_apply]
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_neg,Pi.neg_apply] <;> rfl

end Blocks

end BMSZ.Theory.GoodUnitary.Fair
