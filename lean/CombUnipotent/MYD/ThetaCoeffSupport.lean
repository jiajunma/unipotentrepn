import CombUnipotent.MYD.ThetaCoeffInterval

/-! # Exact multiplicity and support size at arbitrary defect -/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS
open scoped Classical
variable {γ : RootType} {E : ILS} {xs : DualPart} {i δ : ℕ}

theorem cmImage_coeff (hm : γ = .C ∨ γ = .M) (hp : Partition false xs)
    (j : ℤ) (hi : i ∈ cutRange E δ) :
    cm γ j δ (diagonal xs) (generator E) (cmImage xs j E δ i).marked = 1 := by
  rw [cm_sum hm hp,sum_apply,Finset.sum_eq_single_of_mem i hi,generator,Finsupp.single_eq_same]
  intro l hl hn
  exact Finsupp.single_eq_of_ne fun h ↦ hn (cmImage_marked_inj xs j E δ hl hi h.symm)

theorem cm_support (hm : γ = .C ∨ γ = .M) (hp : Partition false xs)
    (j : ℤ) (E : ILS) (δ : ℕ) :
    (cm γ j δ (diagonal xs) (generator E)).support =
      (cutRange E δ).image (fun i ↦ (cmImage xs j E δ i).marked) := by
  ext x
  rw [Finsupp.mem_support_iff,Finset.mem_image]
  constructor
  · intro hn
    by_contra hh
    apply hn
    rw [cm_sum hm hp,sum_apply]
    apply Finset.sum_eq_zero
    exact fun l hl ↦ Finsupp.single_eq_of_ne fun h ↦ hh ⟨l,hl,h.symm⟩
  · rintro ⟨i,hi,rfl⟩
    rw [cmImage_coeff hm hp j hi]
    exact one_ne_zero

/-- Even after forgetting the marks the surviving summands are distinct. -/
theorem cm_support_inj (hm : γ = .C ∨ γ = .M) (hp : Partition false xs)
    (j : ℤ) (E : ILS) (δ : ℕ) :
    Set.InjOn forgetPoint ↑(cm γ j δ (diagonal xs) (generator E)).support := by
  rw [cm_support hm hp]
  intro x hx y hy he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hy
  rw [forgetPoint_eq,forgetPoint_eq] at he
  obtain rfl := cmImage_signed_inj xs j E δ hi hl he
  rfl

theorem cm_support_size (hm : γ = .C ∨ γ = .M) (hp : Partition false xs)
    (j : ℤ) (E : ILS) (δ : ℕ) :
    (cm γ j δ (diagonal xs) (generator E)).support.card =
      min δ (mark E).1.toNat + 1 - (δ - (mark E).2.toNat) := by
  rw [cm_support hm hp,Finset.card_image_iff.mpr (cmImage_marked_inj _ _ _ _),cutRange_card]

theorem cm_ne_zero (hm : γ = .C ∨ γ = .M) (hp : Partition false xs)
    (j : ℤ) (E : ILS) (δ : ℕ) :
    cm γ j δ (diagonal xs) (generator E) ≠ 0 ↔
      δ ≤ (mark E).1.toNat + (mark E).2.toNat := by
  rw [← Finsupp.support_nonempty_iff,cm_support hm hp,Finset.image_nonempty,cutRange_nonempty]

theorem cm_full_size (hm : γ = .C ∨ γ = .M) (hp : Partition false xs)
    (j : ℤ) (E : ILS) (δ : ℕ) :
    (cm γ j δ (diagonal xs) (generator E)).support.card = δ+1 ↔
      δ ≤ (mark E).1.toNat ∧ δ ≤ (mark E).2.toNat := by
  rw [cm_support_size hm hp]
  omega

/-- The corresponding nonvanishing test in B and D. -/
theorem bd_ne_zero {z : Signs} {k : ℕ} (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) :
    bdCorrected γ z.1 z.2 k (generator E) ≠ 0 ↔
      k ≤ (mark E).1.toNat ∧ k ≤ (mark E).2.toNat ∧
      base (E.truncate ((k : ℤ),k)).unmark ≤ z := by
  have hc : E.contains ((k : ℤ),k) ↔ k ≤ (mark E).1.toNat ∧ k ≤ (mark E).2.toNat := by
    cases E with
    | nil =>
      rw [show mark [] = (0,0) from rfl]
      simp only [ILS.contains,Prod.ext_iff]; omega
    | cons x E =>
      rw [show mark (x :: E) = x from rfl]
      simp only [ILS.contains]; omega
  rw [bdCorrected,bdWith_survives ho,← and_assoc,← hc]
  apply and_congr_right
  intro h
  have hw := bdWeight_cut h z.1 z.2 0
  rw [Nat.zero_add] at hw
  have hu : bdWeight z.1 z.2 0 (E.truncate ((k : ℤ),k)) =
      starWeight z (E.truncate ((k : ℤ),k)) := by simp [bdWeight,starWeight]
  simp only [hw,hu,starWeight_eq]
  exact ⟨fun ⟨_,he⟩ ↦ le_of_add he,fun he ↦ ⟨_,sub_add he⟩⟩

end BMSZ.Orbit.MYD.Theta
