import CombUnipotent.MYD.ACInjectionCM
import CombUnipotent.Construction.Quasi

/-! # Injectivity at every fixed real form, including determinant translates -/

namespace DualPart

/-- The four-row comparison starts at row two in B and D, at row
three in C and M, and then repeats every two rows. -/
def ACGap (dp : DualPart) (γ : RootType) : Prop :=
  if γ = .C ∨ γ = .M then PairGap dp.tail (bdLabel (decide (γ = .M))) else PairGap dp γ

def acStart (γ : RootType) (j : ℕ) : ℕ :=
  if γ = .C ∨ γ = .M then 2*j+3 else 2*j+2

variable {dp : DualPart} {γ : RootType} {b : Bool}

theorem acGap_bd (dp : DualPart) (b : Bool) :
    ACGap dp (bdLabel b) ↔ PairGap dp (bdLabel b) := by cases b <;> rfl

theorem acGap_cm (dp : DualPart) (hm : γ = .C ∨ γ = .M) :
    ACGap dp γ ↔ PairGap dp.tail (bdLabel (decide (γ = .M))) := by
  rw [ACGap,ite_eq_left hm]

theorem acGap_iff_rows (h : OrbitInput dp γ) :
    ACGap dp γ ↔ ∀ j, row dp (acStart γ j) = row dp (acStart γ j + 3) →
      row dp (acStart γ j) = 0 := by
  by_cases hm : γ = .C ∨ γ = .M
  · rw [acGap_cm dp hm,PairGap]
    apply forall_congr'
    intro j
    have hi : (bdLabel (decide (γ = .M))).pairStart j = 2*j+2 := by
      rcases hm with rfl|rfl <;> rfl
    have hu := row_tail dp (i := 2*j+2) (by omega)
    have hv := row_tail dp (i := 2*j+2+3) (by omega)
    rw [h.regular] at hu hv
    rw [hi,hu,hv,acStart,ite_eq_left hm]
  · rw [ACGap,ite_eq_right hm,PairGap]
    have hi (j : ℕ) : γ.pairStart j = acStart γ j := by
      cases γ <;> first | rfl | simp at hm
    simp only [hi]

theorem NoFour.acGap (hn : NoFour dp) (h : OrbitInput dp γ) : ACGap dp γ := by
  rw [acGap_iff_rows h]
  intro j
  exact hn _ (by unfold acStart; split <;> omega)

end DualPart

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind}

theorem standardCycle_injective (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hg : ACGap xs (root s)) (z : Signs) :
    Function.Injective (standardCycle (xs := xs) (s := s) (z := z)) := by
  by_cases ht : twists xs s = 2
  · obtain ⟨b,hb,hn⟩ : ∃ b : Bool, root s = bdLabel b ∧ (b = true ∨ xs ≠ []) := by
      unfold twists at ht
      split at ht
      · next hh =>
        rcases hh with rfl|⟨rfl,hn⟩
        · exact ⟨true,rfl,.inl rfl⟩
        · exact ⟨false,rfl,.inr hn⟩
      · contradiction
    have hs := (root_ordinary hr).symm.trans (congrArg ordinary hb)
    rw [hb] at h hg
    have hi := bdCycle_injective h hn ((acGap_bd _ _).mp hg)
    intro t u he
    apply (bdEquiv h hs ht z).injective
    exact Subtype.ext (hi he)
  · obtain ⟨hm,hs,he⟩ :
        ((root s = .C ∨ root s = .M) ∨ root s = .D ∧ xs = []) ∧
        (∀ γ, ordinary γ = s → γ = root s) ∧ twists xs s = 1 := by
      cases s <;> simp [twists,root,quaternionic] at hr ht ⊢
      · intro γ; cases γ <;> simp [ordinary]
      · refine ⟨ht,?_,ht⟩
        intro γ; cases γ <;> simp [ordinary]
      · intro γ; cases γ <;> simp [ordinary]
    have hi : Function.Injective (cmCycle xs (root s)) := by
      rcases hm with hm|⟨hd,rfl⟩
      · exact cmCycle_injective h hm ((acGap_cm _ hm).mp hg)
      · rw [hd] at h ⊢
        exact (zero_D_cycle h).1
    intro t u hh
    rw [standardCM h hr hs he t,standardCM h hr hs he u] at hh
    exact (cmEquiv h hr hs he z).injective (Subtype.ext (hi hh))

/-- The ordinary cycle map is injective on each signature of the full
label set, including the determinant when present. -/
theorem ordinaryCycle_injective (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hg : ACGap xs (root s)) (z : Signs) : Function.Injective (ordinaryCycle h hr z) := by
  let e : Labels xs s z ≃ Standard xs s z := Equiv.prodCongr (nodeEquiv h hr z) (Equiv.refl _)
  exact (standardCycle_injective h hr hg z).comp e.injective

theorem ordinaryCycle_injective_of_noFour (h : OrbitInput xs (root s))
    (hr : quaternionic s = false) (hn : NoFour xs) (z : Signs) :
    Function.Injective (ordinaryCycle h hr z) :=
  ordinaryCycle_injective h hr (hn.acGap h) z

end BMSZ.Construction
