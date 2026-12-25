import CombUnipotent.Construction.MarkedIndices

/-! # Theorem 5.3(b) for B, C, D and the metaplectic group -/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {z : Signs}

private theorem double_case (ht : twists xs s = 2) :
    ∃ b : Bool, root s = bdLabel b ∧ (b = true ∨ xs ≠ []) := by
  unfold twists at ht
  split at ht
  · next h =>
    rcases h with rfl|⟨rfl,hn⟩
    · exact ⟨true,rfl,.inl rfl⟩
    · exact ⟨false,rfl,.inr hn⟩
  · contradiction

private theorem single_case (hr : quaternionic s = false) (ht : twists xs s ≠ 2) :
    ((root s = .C ∨ root s = .M) ∨ root s = .D ∧ xs = []) ∧
    (∀ γ, ordinary γ = s → γ = root s) ∧ twists xs s = 1 := by
  cases s <;> simp [twists,root,quaternionic] at hr ht ⊢
  · intro γ; cases γ <;> simp [ordinary]
  · refine ⟨ht,?_,ht⟩
    intro γ; cases γ <;> simp [ordinary]
  · intro γ; cases γ <;> simp [ordinary]

theorem quasi_standard (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hq : Quasi xs (root s)) (z : Signs) :
    Function.Injective (standardCycle (xs := xs) (s := s) (z := z)) ∧
      Set.range (standardCycle (xs := xs) (s := s) (z := z)) = DiagramFibre xs (root s) z := by
  by_cases ht : twists xs s = 2
  · obtain ⟨b,hb,hn⟩ := double_case ht
    have hs := (root_ordinary hr).symm.trans (congrArg ordinary hb)
    rw [hb] at h hq ⊢
    exact transport_bijOn (prop_4_11_bd h hn hq z) (bdEquiv h hs ht z) (fun _ ↦ rfl)
  · obtain ⟨hm,hs,he⟩ := single_case hr ht
    exact transport_bijOn (prop_4_11_other h hm hq z) (cmEquiv h hr hs he z)
      (standardCM h hr hs he)

private theorem range_comp_surj {α β γ : Type*} {f : α → β} (h : Function.Surjective f) (g : β → γ) :
    Set.range (g ∘ f) = Set.range g := by
  rw [Set.range_comp,Set.range_eq_univ.mpr h,Set.image_univ]

theorem quasi_labels (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hq : Quasi xs (root s)) (z : Signs) :
    Function.Injective (ordinaryCycle h hr z) ∧
      Set.range (ordinaryCycle h hr z) = DiagramFibre xs (root s) z := by
  let e : Labels xs s z ≃ Standard xs s z := Equiv.prodCongr (nodeEquiv h hr z) (Equiv.refl _)
  obtain ⟨hi,he⟩ := quasi_standard h hr hq z
  exact ⟨hi.comp e.injective,(range_comp_surj e.surjective _).trans he⟩

theorem Howe.thm_5_3_b {U : Type*} [Finite U] {A : Type} (m : Howe A)
    (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (hq : Quasi xs (root s))
    (hi : UpperInput U xs s z) (f : Labels xs s z → U) (incl : U → A)
    (hm : ∀ t, incl (f t) = m.ordinaryMap h hr z t) :
    Function.Injective (m.ac xs s z ∘ incl) ∧
      Set.range (m.ac xs s z ∘ incl) = DiagramFibre xs (root s) z := by
  have hb := thm_5_2 h hi (f := f) (Or.inl ⟨hr,A,m,incl,hm⟩)
  obtain ⟨hf,he⟩ := quasi_labels h hr hq z
  have hc : m.ac xs s z ∘ incl ∘ f = ordinaryCycle h hr z :=
    funext fun t ↦ by simp only [Function.comp_apply,hm,m.ac_eq h hr t]
  rw [← hc] at hf he
  constructor
  · intro x y hxy
    obtain ⟨u,rfl⟩ := hb.2 x
    obtain ⟨v,rfl⟩ := hb.2 y
    exact congrArg f (hf hxy)
  · exact (range_comp_surj hb.2 _).symm.trans he

end BMSZ.Construction
