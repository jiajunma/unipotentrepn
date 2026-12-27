import CombUnipotent.Orbit.Nonvanishing
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Perm.Subperm

/-!
# The positivity argument in Construction (10.3)–(10.7)

Lists retain every irreducible label and repeat terms according to their
multiplicity. Passing to weak cycles is allowed to forget labels. Only
positivity of the total dimension on each irreducible is used.
-/

noncomputable section
namespace BMSZ.Analysis.IntegralCycle
open BMSZ.Orbit BMSZ.Orbit.SYD

variable {α β ι : Type*}

/-- Sum of the coefficients of a weak cycle. -/
def degree : Cycle →ₗ[ℤ] ℤ := Finsupp.lsum ℤ fun _ ↦ LinearMap.id

@[simp] theorem degree_basis (x : SYD) : degree (basis x) = 1 := by
  rw [degree,basis,Finsupp.lsum_single]
  rfl

def image (w : α → Cycle) (xs : List α) : Cycle := (xs.map w).sum

@[simp] theorem image_nil (w : α → Cycle) : image w [] = 0 := by simp [image]

@[simp] theorem image_cons (w : α → Cycle) (a : α) (xs : List α) :
    image w (a :: xs) = w a + image w xs := by simp [image]

@[simp] theorem image_append (w : α → Cycle) (xs ys : List α) :
    image w (xs ++ ys) = image w xs + image w ys := by simp [image]

theorem image_flat (w : β → Cycle) (f : α → List β) (xs : List α) :
    image w (xs.flatMap f) = image (fun x ↦ image w (f x)) xs := by
  induction xs <;> simp [*]

theorem image_eq {xs ys : List α} (w : α → Cycle) (h : xs.Perm ys) :
    image w xs = image w ys := (h.map w).sum_eq

theorem positive (w : α → Cycle) (hw : ∀ a, 0 < degree (w a))
    {xs : List α} (h : xs ≠ []) : 0 < degree (image w xs) := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    rw [image_cons,map_add]
    by_cases hl : l = []
    · simpa only [hl,image_nil,map_zero,add_zero] using hw a
    · exact add_pos (hw a) (ih hl)

theorem compare_sublist (w : α → Cycle) {xs ys : List α} (h : xs.Sublist ys)
    (hw : ∀ a ∈ ys, 0 < degree (w a)) :
    degree (image w xs) ≤ degree (image w ys) ∧
    (degree (image w xs) = degree (image w ys) → xs = ys) := by
  induction h with
  | slnil => exact ⟨le_rfl,fun _ ↦ rfl⟩
  | cons a h ih =>
    have hc := ih fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)
    rw [image_cons,map_add]
    have ht := hc.1.trans_lt (lt_add_of_pos_left _ (hw a List.mem_cons_self))
    exact ⟨ht.le,fun he ↦ False.elim (ht.ne he)⟩
  | cons_cons a h ih =>
    have hc := ih fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)
    rw [image_cons,image_cons,map_add,map_add]
    exact ⟨add_le_add le_rfl hc.1,fun he ↦ congrArg (List.cons a) (hc.2 (add_left_cancel he))⟩

theorem compare (w : α → Cycle) {xs ys : List α} (h : xs.Subperm ys)
    (hw : ∀ a ∈ ys, 0 < degree (w a)) :
    degree (image w xs) ≤ degree (image w ys) ∧
    (degree (image w xs) = degree (image w ys) → xs.Perm ys) := by
  obtain ⟨l,hl,hs⟩ := List.subperm_iff.mp h
  have hc := compare_sublist w hs (fun a ha ↦ hw a (hl.mem_iff.mp ha))
  rw [← image_eq w hl]
  exact ⟨hc.1,fun he ↦ (hc.2 he).symm ▸ hl⟩

/-- A single global weak equality and two coefficientwise bounds force
both equalities, signature by signature. The first comparison needs
nonvanishing only on the terms of the predicted first cycle. -/
theorem two_steps (s : Finset ι) (f : ι → α → List β) (w : β → Cycle)
    (hw : ∀ b, 0 < degree (w b))
    (first predicted : ι → List α) (actual : ι → List β)
    (h₁ : ∀ i ∈ s, (first i).Subperm (predicted i))
    (h₂ : ∀ i ∈ s, (actual i).Subperm ((first i).flatMap (f i)))
    (hne : ∀ i ∈ s, ∀ a ∈ predicted i, f i a ≠ [])
    (he : ∑ i ∈ s, image w (actual i) =
      ∑ i ∈ s, image w ((predicted i).flatMap (f i))) :
    ∀ i ∈ s, (first i).Perm (predicted i) ∧ (actual i).Perm ((predicted i).flatMap (f i)) := by
  have lo (i) (hi : i ∈ s) := compare w (h₂ i hi) (fun b _ ↦ hw b)
  have up (i) (hi : i ∈ s) :
      degree (image w ((first i).flatMap (f i))) ≤
        degree (image w ((predicted i).flatMap (f i))) ∧
      (degree (image w ((first i).flatMap (f i))) =
        degree (image w ((predicted i).flatMap (f i))) → (first i).Perm (predicted i)) := by
    rw [image_flat,image_flat]
    exact compare _ (h₁ i hi) (fun a ha ↦ positive w hw (hne i hi a ha))
  have ht := congrArg degree he
  rw [map_sum,map_sum] at ht
  intro i hi
  have h := (Finset.sum_eq_sum_iff_of_le
    (fun j hj ↦ (lo j hj).1.trans (up j hj).1)).mp ht i hi
  have a := (lo i hi).1
  have b := (up i hi).1
  have h₀ := (up i hi).2 (by omega)
  exact ⟨h₀,((lo i hi).2 (by omega)).trans (h₀.flatMap_right _)⟩

end BMSZ.Analysis.IntegralCycle
