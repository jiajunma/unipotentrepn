import CombUnipotent.Construction.Howe

/-! # Fixed-form ordinary indices for (5.1) and (5.2) -/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {γ : RootType} {s : Kind} {z : Signs}

abbrev AtRoot (xs : DualPart) (γ : RootType) (z : Signs) :=
  {p : Node xs // p.t.γ = γ ∧ p.sign = z}
abbrev AtKind (xs : DualPart) (s : Kind) (z : Signs) :=
  {p : Node xs // p.kind = s ∧ p.sign = z}

def rootEquiv (h : OrbitInput xs γ) (z : Signs) :
    (FixedSpecial xs γ z × Selected xs γ) ≃ AtRoot xs γ z where
  toFun x :=
    let t := x.1.val
    let ht := t.property.1
    ⟨⟨t.val,x.2.val,ht.symm ▸ h,by
        rw [ht]
        exact extended_iff.mpr ⟨(mem_atSelection _ _ _ _).mpr t.property,x.2.property⟩⟩,
      ht,x.1.property⟩
  invFun y :=
    let hm := extended_iff.mp (show (y.val.t,y.val.w) ∈ extended xs γ by
      have ht := y.val.mem
      rwa [y.property.1] at ht)
    (⟨⟨y.val.t,(mem_atSelection _ _ _ _).mp hm.1⟩,y.property.2⟩,⟨y.val.w,hm.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two terminal signs of type B are disjoint, even at zero rank. -/
def mergeB (xs : DualPart) (z : Signs) :
    (AtRoot xs .Bplus z ⊕ AtRoot xs .Bminus z) ≃ AtKind xs .B z where
  toFun
    | .inl p => ⟨p.val,by simp [Node.kind,p.property.1,ordinary],p.property.2⟩
    | .inr p => ⟨p.val,by simp [Node.kind,p.property.1,ordinary],p.property.2⟩
  invFun p :=
    if h : p.val.t.γ = .Bplus then .inl ⟨p.val,h,p.property.2⟩
    else .inr ⟨p.val,by
      have hh := p.property.1
      unfold Node.kind at hh
      cases he : p.val.t.γ <;> first | rfl | contradiction | rw [he] at hh; contradiction,
      p.property.2⟩
  left_inv := by
    rintro (p|p) <;> simp [p.property.1]
  right_inv := by
    intro p
    by_cases h : p.val.t.γ = .Bplus <;> simp [h]

private def mergeOne (γ : RootType) (hs : γ = .D ∨ γ = .C ∨ γ = .M) (xs : DualPart) (z : Signs) :
    AtRoot xs γ z ≃ AtKind xs (ordinary γ) z :=
  Equiv.subtypeEquivRight fun p ↦ and_congr_left' (by
    unfold Node.kind
    rcases hs with rfl|rfl|rfl <;> cases p.t.γ <;> decide)

def nodeEquiv (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs) :
    ExtendedAt xs s z ≃ AtKind xs s z := by
  cases s with
  | B =>
    have hb : OrbitInput xs .Bminus := ⟨h.sorted,h.positive,h.parity,by simp,by simp⟩
    exact (Equiv.sumProdDistrib _ _ _).trans
      ((Equiv.sumCongr (rootEquiv (γ := .Bplus) h z) (rootEquiv hb z)).trans (mergeB xs z))
  | C => exact (rootEquiv h z).trans (mergeOne .C (.inr (.inl rfl)) xs z)
  | D => exact (rootEquiv h z).trans (mergeOne .D (.inl rfl) xs z)
  | M => exact (rootEquiv h z).trans (mergeOne .M (.inr (.inr rfl)) xs z)
  | Cstar | Dstar => contradiction

theorem twists_le (xs : DualPart) (s : Kind) : twists xs s ≤ 2 := by
  unfold twists; split <;> decide

namespace Howe
variable {A : Type*} (m : Howe A)

/-- Formula (5.1) or (5.2), depending on the size of the twist factor. -/
def ordinaryMap (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs)
    (x : Labels xs s z) : A :=
  m.twist (nodeEquiv h hr z x.1).val (x.2.castLE (twists_le xs s))

theorem ordinary_injective (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs) :
    Function.Injective (m.ordinaryMap h hr z) := by
  intro x y he
  let r := nodeEquiv h hr z
  have hb (t : Labels xs s z) :
      (t.2.castLE (twists_le xs s)).val < twists xs (r t.1).val.kind := by
    rw [(r t.1).property.1]; exact t.2.isLt
  obtain ⟨ha,hb⟩ := m.injective
    ((r x.1).property.1.trans (r y.1).property.1.symm)
    ((r x.1).property.2.trans (r y.1).property.2.symm) (hb x) (hb y) he
  exact Prod.ext (r.injective (Subtype.ext ha)) (Fin.ext (congrArg (@Fin.val 2) hb))

end Howe
end BMSZ.Construction
