import CombUnipotent.Analysis.CartanLieCount

/-! # An unordered pair of defining weight slots for each positive root copy -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

variable (R : Signature)

def pairSlots : Fin R.pair ≃ Fin R.copies × Fin R.copies :=
  Fintype.equivOfCardEq (by simp [R.multiplicities.1,pow_two])

def shortSlots : Fin R.short ≃ Fin R.copies × Fin R.zeroWeights :=
  Fintype.equivOfCardEq (by simp [R.multiplicities.2.1])

def longSlots : Fin R.long ≃ Triangle R.copies (diagonal R) :=
  Fintype.equivOfCardEq (by rw [triangle_long,Fintype.card_fin])

def slots : R.Positive → Slots R × Slots R
  | ⟨i,.inl ⟨j,b,k⟩⟩ =>
    (.inl (i,(pairSlots R k).1,true), .inl (j.val,(pairSlots R k).2,b))
  | ⟨i,.inr (.inl k)⟩ =>
    (.inl (i,(shortSlots R k).1,true), .inr (shortSlots R k).2)
  | ⟨i,.inr (.inr k)⟩ =>
    (.inl (i,(longSlots R k).1,true), .inl (i,(longSlots R k).2.val,true))

theorem slots_weight (t : Coord R.rank) (a : R.Positive) :
    Weights.axis t (slots R a).1 + Weights.axis t (slots R a).2 = R.rootVal t a := by
  rcases a with ⟨i,(⟨j,(_|_),k⟩|k|k)⟩ <;> simp [Weights.axis,Weights.pm,slots,Signature.rootVal,
    sub_eq_add_neg,two_mul]

theorem slots_diag (a : R.Positive) (he : (slots R a).1 = (slots R a).2) :
    diagonal R = true := by
  rcases a with ⟨i,(⟨j,b,k⟩|k|k)⟩ <;> simp [slots] at he
  · exact ((Finset.mem_Ioi.mp j.property).ne he.1).elim
  · exact triangle_diag _ he.symm

theorem slots_inj : Function.Injective (slots R) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have hij : i = j := by
    rcases a with (⟨u,d,k⟩|k|k) <;> rcases b with (⟨v,c,l⟩|l|l) <;>
      exact (Prod.mk.inj (Sum.inl.inj (congrArg Prod.fst he))).1
  subst j
  congr 1
  rcases a with (⟨u,d,k⟩|k|k) <;> rcases b with (⟨v,c,l⟩|l|l) <;> simp [slots] at he
  · rcases he with ⟨h₁,h₂,h₃,h₄⟩
    have huv : u = v := h₂
    have hkl : k = l := (pairSlots R).injective (Prod.ext h₁ h₃)
    rw [huv,hkl,h₄]
  · exact ((Finset.mem_Ioi.mp u.property).ne he.2.1.symm).elim
  · rw [(shortSlots R).injective (Prod.ext he.1 he.2)]
  · exact ((Finset.mem_Ioi.mp v.property).ne he.2.1).elim
  · rw [(longSlots R).injective (triangle_ext he.1 he.2)]

theorem slots_endpoints (a : R.Positive) {i j : Fin R.rank} {k l : Fin R.copies}
    {b c : Bool} (h : slots R a = (.inl (i,k,b),.inl (j,l,c))) :
    i ≤ j ∧ (i = j → l ≤ k) := by
  rcases a with ⟨i',(⟨j',b',k'⟩|k'|k')⟩ <;> simp [slots] at h
  · rcases h with ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨(Finset.mem_Ioi.mp j'.property).le,
      fun e ↦ ((Finset.mem_Ioi.mp j'.property).ne e).elim⟩
  · rcases h with ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨le_rfl,fun _ ↦ triangle_le _⟩

theorem slots_order (a : R.Positive) : ∃ i k s, slots R a = (.inl (i,k,true),s) := by
  rcases a with ⟨i,(⟨j,b,k⟩|k|k)⟩ <;> exact ⟨_,_,_,rfl⟩

theorem slots_swap (a b : R.Positive) (h : slots R a = (slots R b).swap) : a = b := by
  obtain ⟨i,k,s,ha⟩ := slots_order R a
  obtain ⟨j,l,t,hb⟩ := slots_order R b
  rw [ha,hb,Prod.swap_prod_mk] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  have hi := slots_endpoints R a ha
  have hj := slots_endpoints R b hb
  have e := le_antisymm hi.1 hj.1
  have e' := le_antisymm (hj.2 e.symm) (hi.2 e)
  apply slots_inj R
  rw [ha,hb,e,e']

end BMSZ.Analysis.Polar.Lie
