import CombUnipotent.AC.LayerRegular
import CombUnipotent.AC.FiniteDetection
import CombUnipotent.AC.TwoDenominators
import Mathlib.Algebra.Algebra.Tower

/-! # Stabilization over a polynomial subring of the zeroth layer -/

noncomputable section

namespace BMSZ.AC.Saturation
open Module

variable {B : Type} [Ring B] {H : Ideal B} [H.IsTwoSided]
  {z : Parameter B} {C : Type} [CommRing C]


namespace Parameter

def Exhausts (z : Parameter B) (H : Ideal B) [H.IsTwoSided] (r : ℕ) : Prop :=
  ∀ n, r ≤ n → ∀ x ∈ z.level H (n+1), ∃ y ∈ z.level H n, x - z.t*y ∈ z.level H (n+2)

theorem exhausts_of_onto {r : ℕ}
    (h : ∀ n, r ≤ n → Function.Surjective (z.shift H n)) : z.Exhausts H r := by
  intro n hn x hx
  obtain ⟨y,hy⟩ := h n hn (z.project H (n+1) ⟨x,hx⟩)
  obtain ⟨a,rfl⟩ := z.project_surjective H n y
  rw [z.shift_apply H] at hy
  refine ⟨a.val,a.property,?_⟩
  apply (z.project_zero H (n+1) (⟨x,hx⟩ - z.raise H n a)).mp
  rw [map_sub,hy,sub_self]

end Parameter

namespace Base

variable {P : Type} [CommRing P] [Algebra P C] [IsNoetherianRing B]
  (p : Base z H C)

/-- A scalar lies in the image of the boundary ideal. -/
def over (p : Base z H C) (f : P) : Prop := ∃ a ∈ H, p.reduce a = algebraMap P C f

section
variable [∀ n, Module C (z.Layer H n)] (h : p.Action)
  [∀ n, Module P (z.Layer H n)] [∀ n, IsScalarTower P C (z.Layer H n)]

include h

theorem clears {f g : P} (hf : p.over f) (hg : p.over g) (n : ℕ) :
    Clears ((p.copy n).restrictScalars P) f g := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  obtain ⟨m,hm⟩ := p.uniform_copy h n
  intro y
  obtain ⟨u,hu⟩ := hm a ha y
  obtain ⟨v,hv⟩ := hm b hb y
  rw [ea,← map_pow,IsScalarTower.algebraMap_smul] at hu
  rw [eb,← map_pow,IsScalarTower.algebraMap_smul] at hv
  exact ⟨m,u,v,hu,hv⟩

theorem scalar_regular [IsDomain P] [Module.IsTorsionFree P C]
    {f : P} (hf : f ≠ 0) (n : ℕ) :
    Function.Injective fun x : z.Layer H n ↦ f • x := by
  intro x y e
  apply sub_eq_zero.mp
  apply p.regular h n (algebraMap P C f)
  · intro u v he
    apply smul_right_injective C hf
    change f • u = f • v
    rw [Algebra.smul_def,Algebra.smul_def]
    exact he
  rw [IsScalarTower.algebraMap_smul,smul_sub]
  exact sub_eq_zero.mpr e

end

/-- No lift of P into the centre of B enters this argument. -/
theorem eventual [IsDomain P] [DecompositionMonoid P] [IsNoetherianRing P]
    [Module.Finite P C] [Module.IsTorsionFree P C] {f g : P}
    (hf : f ≠ 0) (hfg : IsRelPrime f g) (ha : p.over f) (hb : p.over g) :
    ∃ r, z.Exhausts H r := by
  let : ∀ n, Module C (z.Layer H n) := p.scalars
  have h : p.Action := p.descent
  let : ∀ n, Module P (z.Layer H n) := fun n ↦ Module.compHom _ (algebraMap P C)
  let : ∀ n, IsScalarTower P C (z.Layer H n) :=
    fun _ ↦ IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨ι,t,j,hj⟩ := free_injection (P := P) (M := C)
  let _ := t
  obtain ⟨r,hr⟩ := stable (z.Layer H) j hj
    (fun n ↦ (p.copy n).restrictScalars P) (p.copy_injective h)
    (fun n ↦ (p.transition h n).restrictScalars P) (p.transition_copy h)
    hf hfg (p.clears h ha hb) (p.scalar_regular h hf)
  exact ⟨r,Parameter.exhausts_of_onto hr⟩

end Base

end BMSZ.AC.Saturation
