import CombUnipotent.LeviExtension.LiftHull
import CombUnipotent.LeviExtension.ColumnPieces

/-! # Preservation of the grading when adjoining homogeneous lifts -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y J : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
  (F : ℕ → End ℂ Y)

def homogeneous : Set Y := {x | ∀ n, F n x = x ∨ F n x = 0}

def Graded (P : Submodule Plane Y) : Prop := ∀ y ∈ P, ∀ n, F n y ∈ P

def Raises (D : Y → Y) : Prop :=
  (∀ y, F 0 (D y) = 0) ∧ ∀ n y, F (n+1) (D y) = D (F n y)

variable {F} {P A : Submodule Plane Y}

theorem raised {d : Y → Y} (hr : Raises F d) (hd : ∀ x ∈ P, d x ∈ P)
    {x : Y} (hx : ∀ n, F n x ∈ P) (n : ℕ) : F n (d x) ∈ P := by
  cases n with
  | zero => rw [hr.1]; exact P.zero_mem
  | succ n => rw [hr.2]; exact hd _ (hx n)

theorem scalar_pieces [IsScalarTower ℂ Plane Y] (hp : ∀ i : Fin 2, Raises F (fun y ↦ (MvPolynomial.X i : Plane) • y))
    {x : Y} (hx : ∀ n, F n x ∈ P) (r : Plane) (n : ℕ) : F n (r • x) ∈ P := by
  induction r using MvPolynomial.induction_on generalizing n with
  | C c =>
    change F n (algebraMap ℂ Plane c • x) ∈ P
    rw [IsScalarTower.algebraMap_smul,map_smul]
    exact (P.restrictScalars ℂ).smul_mem _ (hx n)
  | add r t hr ht =>
    rw [add_smul,map_add]
    exact P.add_mem (hr n) (ht n)
  | mul_X r i hr =>
    rw [mul_comm,mul_smul]
    exact raised (hp i) (fun x h ↦ P.smul_mem _ h) hr n

theorem graded_enlarge [IsScalarTower ℂ Plane Y] {D : J → End Plane Y} {T : Finset Y}
    (hp : ∀ i : Fin 2, Raises F (fun y ↦ (MvPolynomial.X i : Plane) • y))
    (hd : ∀ j, Raises F (D j)) (ha : Graded F A) (ht : (T : Set Y) ⊆ homogeneous F) :
    Graded F (enlarge A D T) := by
  let L := enlarge A D T
  let W : Submodule Plane Y :=
    { carrier := {x | ∀ n, F n x ∈ L}
      zero_mem' := fun n ↦ by rw [map_zero]; exact L.zero_mem
      add_mem' := fun {x y} hx hy n ↦ by rw [map_add]; exact L.add_mem (hx n) (hy n)
      smul_mem' := fun r _ hx ↦ scalar_pieces hp hx r }
  have ha' : A ≤ W := fun _ hx n ↦ original_le (ha _ hx n)
  have ht' : (T : Set Y) ⊆ W := by
    intro x hx n
    rcases ht hx n with h|h
    · rw [h]
      exact lifts_mem hx
    · rw [h]
      exact L.zero_mem
  have hd' : Preserves D W :=
    fun j _ hy ↦ raised (hd j) (enlarged_stable (D := D) (A := A) (T := T) j) hy
  exact fun _ hx ↦ enlarge_le ha' ht' hd' hx

theorem block_graded {ι : Type} {r : ι → ℕ} (π : Y →ₗ[Plane] (ι → Plane))
    (he : ∀ n y, π (F n y) = piece r n (π y)) (h : Graded F P) :
    GradedBlock r (P.map π) := by
  rintro _ ⟨x,hx,rfl⟩ n
  exact ⟨_,h x hx n,he n x⟩

end BMSZ.Theory.LeviExtension.CompactLift
