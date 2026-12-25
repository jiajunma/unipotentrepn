import CombUnipotent.Orbit.StringFamily
import CombUnipotent.Orbit.FamilyDeterminant

/-! # The action of the multiplicity spaces on the string model -/

noncomputable section

namespace BMSZ.Orbit.StringFamily
open Module LinearMap ClassicalSpace StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {l : ℕ}
  (A : StringFamily C l)

abbrev Factors := ∀ i, (A.M i).V ≃ₗ[ℂ] (A.M i).V

def action (g : A.Factors) : A.module ≃ₗ[ℂ] A.module :=
  LinearEquiv.piCongrRight fun i ↦ LinearEquiv.piCongrRight fun _ ↦ g i

theorem apply (g : A.Factors) (x : A.module) (i : Fin l) (j : Fin (i.val+1)) :
    A.action g x i j = g i (x i j) := rfl

theorem faithful : Function.Injective A.action := by
  intro f g he
  funext i
  apply LinearEquiv.ext
  intro x
  have ht := congrArg (fun e : A.module ≃ₗ[ℂ] A.module ↦ e (Pi.single i (fun _ ↦ x)) i 0) he
  simpa only [apply,Pi.single_eq_same] using ht

theorem commutes (g : A.Factors) (x : A.module) : A.X (A.action g x) = A.action g (A.X x) := by
  funext i j
  cases j using Fin.lastCases <;> simp [X,apply,BMSZ.Orbit.OrthogonalFamily.sum_apply]

theorem isometry {g : A.Factors} (h : ∀ i, g i ∈ (A.M i).space.isometryGroup) :
    A.action g ∈ A.family.space.isometryGroup := by
  intro x y
  rw [A.family.form,A.family.form]
  apply Finset.sum_congr rfl
  intro i _
  change pairing (A.M i).space i.val (A.action g x i) (A.action g y i) =
    pairing (A.M i).space i.val (x i) (y i)
  rw [pairing_apply,pairing_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (h i _ _)

theorem centralizes {g : A.Factors} (h : ∀ i, g i ∈ (A.M i).space.realGroup) :
    A.action g ∈ realCentralizer A.family.space A.X := by
  refine ⟨⟨A.isometry (fun i ↦ (h i).1),?_⟩,A.commutes g⟩
  exact fun x ↦ funext fun i ↦ funext fun j ↦ (h i).2 (x i j)

theorem det_action (g : A.Factors) : LinearMap.det (A.action g).toLinearMap =
    ∏ i : Fin l, (LinearMap.det (g i).toLinearMap) ^ (i.val+1) := by
  rw [action,det_family]
  apply Finset.prod_congr rfl
  intro i _
  rw [det_family,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

def levi : (∀ i, (A.M i).space.realGroup) →* realCentralizer A.family.space A.X where
  toFun g := ⟨A.action (fun i ↦ (g i).val),A.centralizes fun i ↦ (g i).prop⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (LinearEquiv.ext fun _ ↦ rfl)

theorem levi_injective : Function.Injective A.levi := by
  intro f g h
  have he : (fun i ↦ (f i).val) = (fun i ↦ (g i).val) := A.faithful (congrArg Subtype.val h)
  exact funext fun i ↦ Subtype.ext (congrFun he i)

end BMSZ.Orbit.StringFamily
