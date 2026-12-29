import CombUnipotent.AC.FiniteDetection
import CombUnipotent.AC.LayerRegular

/-! # Separation using right generators and a left Noetherian module -/

noncomputable section

namespace BMSZ.AC.Saturation
open Module

variable {B : Type} [Ring B] (H : Ideal B) [H.IsTwoSided]


/-- Primeness in the form used on the right generators of the intersection. -/
def Prime (B : Type) [Ring B] : Prop :=
  ∀ a b : B, (∀ r, a*r*b = 0) → a = 0 ∨ b = 0

namespace Parameter
variable (z : Parameter B)

def intersection : Submodule Bᵐᵒᵖ B where
  carrier := {x | ∀ n, x ∈ z.level H n}
  zero_mem' n := (z.level H n).zero_mem
  add_mem' hx hy n := (z.level H n).add_mem (hx n) (hy n)
  smul_mem' a _ hx n := (z.level H n).mul_mem_right a.unop (hx n)

omit [H.IsTwoSided] in
theorem divisibility [IsNoetherianRing B] {ι : Type} [Finite ι] (x : ι → B)
    (hi : Function.Injective (fun a : B ↦ fun i ↦ a*x i)) :
    ∃ c, ∀ b, (∀ i, b*x i ∈ z.power (c+1)) → b ∈ z.power 1 := by
  let f : B →ₗ[B] (ι → B) :=
    { toFun b i := b*x i
      map_add' a b := funext fun i ↦ add_mul a b (x i)
      map_smul' a b := funext fun i ↦ mul_assoc a b (x i) }
  let u (n : ℕ) : (ι → B) →ₗ[B] (ι → B) :=
    { toFun v i := z.t^n * v i
      map_add' v w := funext fun i ↦ mul_add _ (v i) (w i)
      map_smul' b v := funext fun i ↦ ((z.central b).pow_left n).left_comm (v i) }
  have hu (n : ℕ) (v : ι → B) : u (n+1) v = z.t • u n v := by
    funext i
    change z.t^(n+1) * v i = z.t * (z.t^n * v i)
    rw [pow_succ',mul_assoc]
  obtain ⟨c,hc⟩ := stable_preimages (LinearMap.range f) u fun n v hv ↦ by
    rw [hu]
    exact Submodule.smul_mem _ _ hv
  refine ⟨c,fun b hb ↦ ?_⟩
  change ∀ i, ∃ a : B, z.t^(c+1)*a = b*x i at hb
  choose v hv using hb
  have e : u (c+1) v = f b := funext hv
  obtain ⟨a,ha⟩ := hc v ⟨b,e.symm⟩
  refine ⟨a,?_⟩
  rw [pow_one]
  apply (show Function.Injective f from hi)
  rw [← smul_eq_mul,map_smul,ha,← hu,e]

/-- The intersection of all the saturated powers is zero. -/
def Separated : Prop := ∀ x, (∀ n, x ∈ z.level H n) → x = 0

theorem separated [IsNoetherianRing B] [IsNoetherianRing Bᵐᵒᵖ]
    (hp : Prime B) (h : ∃ a ∈ H, ∀ m : ℕ, a^m ∉ z.power 1) :
    z.Separated H := by
  intro y hy
  by_contra ne
  let f : Bᵐᵒᵖ →ₗ[Bᵐᵒᵖ] B :=
    ⟨⟨MulOpposite.unop,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  letI : IsNoetherian Bᵐᵒᵖ B := isNoetherian_of_surjective f
    (LinearMap.range_eq_top.mpr fun x ↦ ⟨MulOpposite.op x,rfl⟩)
  obtain ⟨d,x,hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (z.intersection H))
  have hi := detect x y ne hp (fun r ↦ by
    rw [hx]
    exact fun n ↦ (z.level H n).mul_mem_left r (hy n))
  obtain ⟨c,hc⟩ := z.divisibility x hi
  obtain ⟨m,hm⟩ := uniform H (z.power (c+1))
  obtain ⟨a,ha,hn⟩ := h
  apply hn m
  apply hc
  intro i
  apply letter_pow ha
  rw [← hm]
  have u : x i ∈ z.intersection H := hx ▸
    (Submodule.subset_span (R := Bᵐᵒᵖ) (Set.mem_range_self i))
  exact u (c+1)

end Parameter

end BMSZ.AC.Saturation
