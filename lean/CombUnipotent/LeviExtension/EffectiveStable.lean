import CombUnipotent.LeviExtension.EffectiveAmbient

/-! # Coordinate stability gives the action of the whole target algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


variable {G S X U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup X] [Module ℂ X]
  [FiniteDimensional ℂ X] [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
  (u : G → S ⊗[ℂ] X) (c d : S) (W : Submodule ℂ (G → U))

theorem target_stable
    (hc : ∀ y ∈ W, Function.const G c • y ∈ W)
    (hd : ∀ y ∈ W, Function.const G d • y ∈ W)
    (hu : ∀ l : Dual ℂ X, ∀ y ∈ W, (fun g ↦ read l (u g)) • y ∈ W)
    (b : G → S) (hb : b ∈ target u c d) :
    ∀ y ∈ W, b • y ∈ W := by
  refine Algebra.adjoin_induction (motive := fun z _ ↦ ∀ y ∈ W, z • y ∈ W) ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨i,rfl⟩
    rcases i with i|b
    · exact hu _
    · cases b
      · exact hd
      · exact hc
  · intro r y hy
    change promote G S (algebraMap ℂ (G → ℂ) r) • y ∈ W
    rw [promote_smul]
    exact W.smul_mem r hy
  · intro a b _ _ ha hb y hy
    rw [add_smul]
    exact W.add_mem (ha y hy) (hb y hy)
  · intro a b _ _ ha hb y hy
    rw [mul_smul]
    exact ha _ (hb y hy)

/-- The original functions with scalars extended by the entries of
the symbol. The action remains pointwise. -/
def asTarget
    (hc : ∀ y ∈ W, Function.const G c • y ∈ W)
    (hd : ∀ y ∈ W, Function.const G d • y ∈ W)
    (hu : ∀ l : Dual ℂ X, ∀ y ∈ W, (fun g ↦ read l (u g)) • y ∈ W) :
    Submodule (target u c d) (G → U) where
  carrier := W
  add_mem' := W.add_mem
  zero_mem' := W.zero_mem
  smul_mem' := fun b ↦ target_stable u c d W hc hd hu _ b.property _

def asUnit (hu : ∀ l : Dual ℂ X, ∀ y ∈ W, (fun g ↦ read l (u g)) • y ∈ W) :
    Submodule (target u 1 1) (G → U) :=
  asTarget u 1 1 W (fun y hy ↦ by change (1 : G → S) • y ∈ W; rwa [one_smul])
    (fun y hy ↦ by change (1 : G → S) • y ∈ W; rwa [one_smul]) hu

end BMSZ.Theory.LeviExtension.Effective
