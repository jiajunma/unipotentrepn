import CombUnipotent.Specht.StripAverage

/-! # Extending the negative block across an extra signed factor -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Roots Sum
variable {I J K L Z : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype Z]
  (e : I ⊕ J ≃ K) (d : J ⊕ Z ≃ L)

def extra : I ⊕ L ≃ K ⊕ Z :=
  ((sumCongr (Equiv.refl I) d.symm).trans (sumAssoc I J Z).symm).trans
    (sumCongr e (Equiv.refl Z))

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype Z] in
@[simp] theorem extra_left (i : I) : extra e d (inl i) = inl (e (inl i)) := rfl

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype Z] in
@[simp] theorem extra_middle (j : J) :
    extra e d (inr (d (inl j))) = inl (e (inr j)) := by simp [extra]

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype Z] in
@[simp] theorem extra_right (z : Z) :
    extra e d (inr (d (inr z))) = inr z := by simp [extra]

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype Z] in
theorem extra_block (x : SignedPerm I × SignedPerm J) (y : SignedPerm Z) :
    block (extra e d) (x.1,block d (x.2,y)) = blocks (block e x,y) := by
  refine SignedPerm.ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    obtain ⟨i|j,rfl⟩ := (extra e d).surjective k
  · rw [block_left]; simp
  · rw [block_right]; obtain ⟨u|v,rfl⟩ := d.surjective j <;> simp
  · rw [block_sign_left]; simp
  · rw [block_sign_right]; obtain ⟨u|v,rfl⟩ := d.surjective j <;> simp

def fill (m : K → Bool) : K ⊕ Z → Bool := Sum.elim m (fun _ ↦ true)

theorem weight_fill (m : K → Bool) :
    weight (fill (Z := Z) m) = weight m + Fintype.card Z := by
  unfold weight
  rw [Fintype.card_congr (Equiv.subtypeSum (p := fun i ↦ fill m i = true)),Fintype.card_sum]
  simp [fill]
  exact Fintype.card_congr (Equiv.refl _)

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype Z] in
theorem fill_iff (m : K ⊕ Z → Bool) :
    fill (m ∘ inl) = m ↔ ∀ z, m (inr z) = true := by
  constructor
  · intro h z
    exact (congrFun h (inr z)).symm
  · intro h
    funext k
    cases k with
    | inl i => rfl
    | inr z => exact (h z).symm

def extendColor (d : J ⊕ Z ≃ L) (m : Colors K (Fintype.card J)) :
    Colors (K ⊕ Z) (Fintype.card L) :=
  ⟨fill m.val,by rw [weight_fill,m.prop,← Fintype.card_congr d,Fintype.card_sum]⟩

theorem extend_inj : Function.Injective (extendColor (K := K) d) := by
  intro m t h
  exact Subtype.ext (funext fun k ↦ congrArg (fun u ↦ u.val (inl k)) h)

theorem extend_range (m : Colors (K ⊕ Z) (Fintype.card L)) :
    m ∈ Set.range (extendColor d) ↔ ∀ z, m.val (inr z) = true := by
  constructor
  · rintro ⟨r,rfl⟩ z
    rfl
  · intro h
    have he := (fill_iff m.val).mpr h
    have hc : weight (m.val ∘ inl) = Fintype.card J := by
      apply Nat.add_right_cancel (m := Fintype.card Z)
      rw [← weight_fill,he,m.prop,← Fintype.card_congr d,Fintype.card_sum]
    exact ⟨⟨_,hc⟩,Subtype.ext he⟩

omit [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype Z] in
theorem extra_coloring : coloring (extra e d) = fill (coloring e) := by
  funext k
  obtain ⟨i|j,rfl⟩ := (extra e d).surjective k
  · rw [coloring_apply]; simp [fill]
  · rw [coloring_apply]; obtain ⟨u|v,rfl⟩ := d.surjective j <;> simp [fill]

end BMSZ.Counting.Wreath
