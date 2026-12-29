import CombUnipotent.Homogeneous.DoubleRankRoute

/-! # Multiplicities of signed one-row cuts at a fixed orbit -/

noncomputable section
namespace BMSZ.Homogeneous
open BMSZ.Orbit SYD
open scoped Classical

variable {xs : DualPart} {F E Z : SYD} {b : Analysis.Kind} {a p q : Signs}

/-- The characteristic function with values in the coefficient
ring of signed cycles. -/
def rankUnit (P : Prop) : ℤ := if P then 1 else 0

theorem rankUnit_disjoint {P Q : Prop} (h : P → Q → False) :
    rankUnit P + rankUnit Q = rankUnit (P ∨ Q) := by
  by_cases hp : P
  · simp [rankUnit,hp,show ¬ Q from h hp]
  simp [rankUnit,hp]

theorem single_coordinate (F Z : SYD) :
    basis F (point Z) = rankUnit (point Z = point F) := by
  rw [basis,Finsupp.single_apply,rankUnit,eq_comm]
  split <;> simp_all

theorem cut_choice (P : Signs → Prop) :
    (∃ a : Signs, a ≤ hd E ∧ a.1 + a.2 = 1 ∧ P a) ↔
      (0 < (hd E).1 ∧ P (1,0)) ∨ (0 < (hd E).2 ∧ P (0,1)) := by
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,hu,hp⟩
    change x + y = 1 at hu
    rcases show x = 1 ∧ y = 0 ∨ x = 0 ∧ y = 1 by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨hx,hp⟩
    exact Or.inr ⟨hy,hp⟩
  rintro (⟨hx,hp⟩|⟨hy,hp⟩)
  · exact ⟨(1,0),⟨hx,Nat.zero_le _⟩,rfl,hp⟩
  exact ⟨(0,1),⟨Nat.zero_le _,hy⟩,rfl,hp⟩

/-- Either cut is allowed when it exists, but they cannot give
the same final label. This applies at either step of the lift. -/
theorem split_coordinate (f : SYD → SYD.Cycle) (P : Signs → Prop)
    (hv : ∀ a : Signs, a ≤ hd E → a.1 + a.2 = 1 →
      f ((0,0) :: remove E a) (point Z) = rankUnit (P a))
    (hu : ∀ a a' : Signs, a ≤ hd E → a.1 + a.2 = 1 → a' ≤ hd E → a'.1 + a'.2 = 1 →
      P a → P a' → a = a') :
    signedSplit E f (point Z) =
      rankUnit (∃ a : Signs, a ≤ hd E ∧ a.1 + a.2 = 1 ∧ P a) := by
  have hn : (0 < (hd E).1 ∧ P (1,0)) → (0 < (hd E).2 ∧ P (0,1)) → False := by
    rintro ⟨h,hp⟩ ⟨h',hp'⟩
    exact absurd (hu (1,0) (0,1) ⟨h,Nat.zero_le _⟩ rfl ⟨Nat.zero_le _,h'⟩ rfl hp hp')
      (by decide)
  rw [signedSplit,add_apply,cut_choice,← rankUnit_disjoint hn]
  congr 1
  · by_cases h : 0 < (hd E).1
    · rw [ite_eq_left h,hv (1,0) ⟨h,Nat.zero_le _⟩ rfl,and_iff_right h]
    simp [h,rankUnit]
  by_cases h : 0 < (hd E).2
  · rw [ite_eq_left h,hv (0,1) ⟨Nat.zero_le _,h⟩ rfl,and_iff_right h]
  simp [h,rankUnit]

theorem remove_recover {a' : Signs} (ha : a ≤ hd E) (ha' : a' ≤ hd E)
    (he : point ((0,0) :: remove E a) = point ((0,0) :: remove E a')) : a = a' := by
  have hu : CutTail a E ((0,0) :: remove E a) := ⟨ha,rfl⟩
  have hv : CutTail a' E ((0,0) :: remove E a) := ⟨ha',point_tail he⟩
  exact hu.unique.symm.trans hv.unique

theorem cut_coordinate (h : Situation b xs E) (hn : (cols E).sum ≠ xs.tail.sum)
    (hz : HasShape Z xs) :
    signedSplit E basis (point Z) = rankUnit (Descends Z E) := by
  rw [cuts_iff h hn hz]
  exact split_coordinate _ _ (fun _ _ _ ↦ single_coordinate _ _)
    (fun _ _ ha _ ha' _ h₁ h₂ ↦ remove_recover ha ha' (h₁.symm.trans h₂))

end BMSZ.Homogeneous
