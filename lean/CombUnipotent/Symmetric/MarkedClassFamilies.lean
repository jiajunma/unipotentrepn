import CombUnipotent.Symmetric.MarkedClassTests

/-! # Families of irreducible classes and families of scalar characters -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module FiniteIrrep

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {n : ℕ} {x : Marked n} {u : Bool} (B : Basis (Fin n) ℂ V)
  (e : x.motions u → G)
variable (T : (Fin n → ℤ) → G →* ℂ)
  (d : (Fin n → ℤ) → Dual ℂ (diagonalLie B)) (z : G) (c : ℂ)

/-- The three conditions hold for all classes in the translated family. -/
def ClassFamily (Γ : (Fin n → ℤ) → IrrepClasses G) : Prop :=
  (∀ ν β, classTensor (Γ ν) (Γ (ν + β)) (T β)) ∧
  (∀ ν, classDerivative B e (Γ ν) (d ν)) ∧
  ∀ ν, classValue (Γ ν) z c

/-- The distinguished scalar includes the central sign on a genuine sheet. -/
def ScalarFamily (γ : (Fin n → ℤ) → G →* ℂ) : Prop :=
  (∀ ν β, γ (ν + β) = γ ν * T β) ∧
  (∀ ν, HasCartanDifferential B e (γ ν) (d ν)) ∧
  ∀ ν, γ ν z = c

variable [IsMulCommutative G]

theorem classFamily_iff (Γ : (Fin n → ℤ) → IrrepClasses G) :
    ClassFamily B e T d z c Γ ↔
      ScalarFamily B e T d z c (fun ν ↦ FiniteIrrep.characterEquiv G (Γ ν)) := by
  unfold ClassFamily ScalarFamily classTensor classDerivative classValue
  exact and_congr
    (forall_congr' fun _ ↦ forall_congr' fun _ ↦ all_tensor_iff _ _ _)
    (and_congr (forall_congr' fun _ ↦ all_coefficients_iff _ _ _ _)
      (forall_congr' fun _ ↦ all_values_iff _ _ _))

def familyEquiv :
    {Γ // ClassFamily B e T d z c Γ} ≃ {γ // ScalarFamily B e T d z c γ} :=
  Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) (FiniteIrrep.characterEquiv G))
    (classFamily_iff B e T d z c)

theorem familyEquiv_apply (Γ : {Γ // ClassFamily B e T d z c Γ}) (ν : Fin n → ℤ) :
    (familyEquiv B e T d z c Γ).val ν = FiniteIrrep.characterEquiv G (Γ.val ν) := rfl

theorem familyEquiv_symm (γ : {γ // ScalarFamily B e T d z c γ}) (ν : Fin n → ℤ) :
    ((familyEquiv B e T d z c).symm γ).val ν = (FiniteIrrep.line (γ.val ν)).classOf := rfl

end BMSZ.Counting.Symmetric.Marked.Cartan
