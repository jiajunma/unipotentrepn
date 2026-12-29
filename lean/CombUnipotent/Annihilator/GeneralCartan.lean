import CombUnipotent.Annihilator.HighestVector
import CombUnipotent.Annihilator.WeightSeries

/-! # Generalized Cartan weights on locally finite fibres -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag
open Module LieModule Wall
open scoped Classical

variable {D : LieData} (B : Flag D)
attribute [local instance] BMSZ.Counting.Continuation.AV.Flag.cartan
variable (M : Fibre D.U)

def CartanStable (V : Submodule ℂ M.V) : Prop :=
  ∀ H : B.h, ∀ v ∈ V, M.d (D.gen H.val) v ∈ V

def CartanFinite : Prop :=
  ∀ x : M.V, ∃ W : Submodule ℂ M.V, FiniteDimensional ℂ W ∧ x ∈ W ∧ B.CartanStable M W

@[instance_reducible]
def cartanAction : LieRingModule B.h M.V where
  bracket H x := M.d (D.gen H.val) x
  add_lie X Y x := by
    change M.d (D.gen (X.val + Y.val)) x = _
    rw [map_add,map_add,LinearMap.add_apply]
  lie_add X x y := map_add _ _ _
  leibniz_lie X Y x := by
    change M.d (D.gen X.val) (M.d (D.gen Y.val) x) =
      M.d (D.gen ⁅X.val,Y.val⁆) x + M.d (D.gen Y.val) (M.d (D.gen X.val) x)
    rw [commutator_action,sub_add_cancel]

@[instance_reducible]
def cartanModule : letI := B.cartanAction M; LieModule ℂ B.h M.V := by
  letI := B.cartanAction M
  exact {
    smul_lie := by
      intro a X v
      change M.d (D.gen (a • X.val)) v = a • M.d (D.gen X.val) v
      rw [map_smul,map_smul,LinearMap.smul_apply]
    lie_smul := fun a X v ↦ map_smul (M.d (D.gen X.val)) a v }

/-- The joint generalized weight space, with unrestricted nilpotence orders. -/
def general (φ : B.h → ℂ) : Submodule ℂ M.V :=
  letI := B.cartanAction M
  letI := B.cartanModule M
  (genWeightSpace M.V φ).toSubmodule

theorem general_pow {φ : B.h → ℂ} {x : M.V} (hx : x ∈ B.general M φ) (H : B.h) :
    ∃ k : ℕ, ((M.d (D.gen H.val) - φ H • (1 : Module.End ℂ M.V)) ^ k) x = 0 := by
  letI := B.cartanAction M
  letI := B.cartanModule M
  exact (mem_genWeightSpace M.V φ x).mp hx H

theorem general_split (hf : B.CartanFinite M) {V : Submodule ℂ M.V}
    (hs : B.CartanStable M V) : V ≤ ⨆ φ, V ⊓ B.general M φ := by
  intro x hx
  obtain ⟨W,hw,hxw,hsw⟩ := hf x
  let _ := B.cartanAction M
  let _ := B.cartanModule M
  let U : LieSubmodule ℂ B.h M.V :=
    { toSubmodule := V ⊓ W
      lie_mem := fun {H v} hv ↦ ⟨hs H v hv.1,hsw H v hv.2⟩ }
  have : FiniteDimensional ℂ U :=
    Submodule.finiteDimensional_of_le (show V ⊓ W ≤ W from inf_le_right)
  suffices hu : ⊤ ≤ (⨆ φ, V ⊓ B.general M φ).comap U.incl.toLinearMap from
    hu (Submodule.mem_top (x := (⟨x,hx,hxw⟩ : U)))
  rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top ℂ B.h U)]
  apply iSup_le
  intro φ y hy
  exact Submodule.mem_iSup_of_mem φ (show y.val ∈ V ⊓ B.general M φ from
    ⟨y.prop.1,map_genWeightSpace_le (χ := φ) U.incl ⟨y,hy,rfl⟩⟩)

end BMSZ.Counting.Continuation.AV.Flag
