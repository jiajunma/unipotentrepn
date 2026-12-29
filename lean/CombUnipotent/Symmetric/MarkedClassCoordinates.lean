import CombUnipotent.Symmetric.MarkedClassFamilies

/-! # The character family in arbitrary group coordinates -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module FiniteIrrep

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {n : ℕ} {x : Marked n} {u : Bool} (B : Basis (Fin n) ℂ V)
  (e : x.motions u → G)
variable (T : (Fin n → ℤ) → G →* ℂ)
  (d : (Fin n → ℤ) → Dual ℂ (diagonalLie B)) (z : G) (c : ℂ)
variable {H : Type} [Group H] (f : H ≃* G)

theorem scalarFamily_transport_iff (γ : (Fin n → ℤ) → G →* ℂ) :
    ScalarFamily B e T d z c γ ↔
      ScalarFamily B (fun v ↦ f.symm (e v)) (fun β ↦ transport f (T β)) d (f.symm z) c
        (fun ν ↦ transport f (γ ν)) := by
  unfold ScalarFamily
  exact and_congr
    (forall_congr' fun _ ↦ forall_congr' fun _ ↦ transport_translation_iff f _ _ _)
    (and_congr (forall_congr' fun _ ↦ transport_derivative_iff f _ _ _ _)
      (forall_congr' fun _ ↦ transport_value_iff f _ _ _))

def scalarTransport :
    {γ // ScalarFamily B e T d z c γ} ≃
      {χ // ScalarFamily B (fun v ↦ f.symm (e v)) (fun β ↦ transport f (T β))
        d (f.symm z) c χ} :=
  Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) (transport f))
    (scalarFamily_transport_iff B e T d z c f)

variable [IsMulCommutative G]

def coordinateFamilyEquiv :
    {Γ // ClassFamily B e T d z c Γ} ≃
      {χ // ScalarFamily B (fun v ↦ f.symm (e v)) (fun β ↦ transport f (T β))
        d (f.symm z) c χ} :=
  (familyEquiv B e T d z c).trans (scalarTransport B e T d z c f)

theorem coordinateFamilyEquiv_apply (Γ : {Γ // ClassFamily B e T d z c Γ})
    (ν : Fin n → ℤ) (h : H) :
    (coordinateFamilyEquiv B e T d z c f Γ).val ν h =
      FiniteIrrep.characterEquiv G (Γ.val ν) (f h) := rfl

theorem coordinateFamilyEquiv_symm
    (χ : {χ // ScalarFamily B (fun v ↦ f.symm (e v)) (fun β ↦ transport f (T β))
      d (f.symm z) c χ}) (ν : Fin n → ℤ) :
    ((coordinateFamilyEquiv B e T d z c f).symm χ).val ν =
      (FiniteIrrep.line ((χ.val ν).comp f.symm.toMonoidHom)).classOf := rfl

theorem coordinateFamilyEquiv_action (Γ : {Γ // ClassFamily B e T d z c Γ})
    (ν : Fin n → ℤ) (P : FiniteIrrep G) (hp : P.classOf = Γ.val ν) (h : H) (v : P.V) :
    P.act (f h) v = (coordinateFamilyEquiv B e T d z c f Γ).val ν h • v := by
  rw [coordinateFamilyEquiv_apply, ← representative_character _ P hp, P.character_apply]

end BMSZ.Counting.Symmetric.Marked.Cartan
