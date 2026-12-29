import CombUnipotent.Annihilator.GeneralCartan

/-! # A Cartan-stable subquotient with a weight shift -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag
open Module LieModule Wall
open scoped Classical

variable {D : LieData} {B : Flag D}
variable {M N : Fibre D.U} {U V : Submodule ℂ M.V}
  {ι : Type} {b : Basis ι ℂ N.V} {ω : ι → B.Weight}

/-- Scalar shift on the target. The source may have Jordan blocks. -/
structure ShiftLayer (M N : Fibre D.U) (U V : Submodule ℂ M.V) (τ : B.Weight) where
  stable : B.CartanStable M V
  q : V →ₗ[ℂ] N.V
  surj : Function.Surjective q
  kernel (v : V) : q v = 0 ↔ v.val ∈ U
  action (H : B.h) (v : V) :
    q ⟨M.d (D.gen H.val) v,stable H v v.prop⟩ = N.d (D.gen H.val) (q v) + τ H • q v

def unshift (B : Flag D) (f : Factor M N U V) : ShiftLayer M N U V (0 : B.Weight) where
  stable H v hv := f.stable (D.gen H.val) ⟨v,hv⟩
  q := f.q
  surj := f.surj
  kernel := f.kernel
  action H v := by rw [f.action,LinearMap.zero_apply,zero_smul,add_zero]

/-- A linear functional with a fixed eigenvalue vanishes on every
generalized weight that has a different value at H. -/
theorem general_functional {φ : B.h → ℂ} (hs : B.CartanStable M V)
    (x : V) (hx : x.val ∈ B.general M φ) (H : B.h)
    (e : Dual ℂ V) (a : ℂ)
    (he : ∀ v : V, e ⟨M.d (D.gen H.val) v,hs H v v.prop⟩ = a * e v)
    (hne : e x ≠ 0) : a = φ H := by
  obtain ⟨k,hk⟩ := B.general_pow M hx H
  clear hx
  induction k generalizing x with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at hk
    exact (hne ((congrArg e (show x = 0 from Subtype.ext hk)).trans (map_zero e))).elim
  | succ k ih =>
    by_contra h
    let z : V := ⟨M.d (D.gen H.val) x,hs H x x.prop⟩
    apply h (ih (z - φ H • x) ?_ ?_)
    · rw [map_sub,map_smul,smul_eq_mul,show e z = a * e x from he x,← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr h) hne
    · rw [pow_succ,mul_apply_eq_comp] at hk
      exact hk

namespace ShiftLayer
variable {τ : B.Weight} (f : ShiftLayer M N U V τ)

/-- Restrict the quotient map to a generalized weight. -/
def atWeight (μ : B.Weight) : (V ⊓ B.general M μ : Submodule ℂ M.V) →ₗ[ℂ] N.V :=
  f.q.comp (Submodule.inclusion inf_le_left)

theorem label (h : B.EigenBasis (M := N) b ω) {φ : B.h → ℂ} (x : V)
    (hx : x.val ∈ B.general M φ) {i : ι} (hi : i ∈ (b.repr (f.q x)).support) (H : B.h) :
    ω i H + τ H = φ H := by
  refine general_functional f.stable x hx H ((b.coord i).comp f.q) _ ?_
    (Finsupp.mem_support_iff.mp hi)
  intro v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,f.action,map_add,h.on_coord,
    map_smul,smul_eq_mul,add_mul]

theorem image (h : B.EigenBasis (M := N) b ω) {μ : B.Weight} (x : V)
    (hx : x.val ∈ B.general M μ) :
    f.q x ∈ B.spaceAt N (μ - τ) := by
  rw [← decomposition b (f.q x)]
  refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
  have e : ω i = μ - τ := eq_sub_iff_add_eq.mpr (LinearMap.ext (f.label h x hx hi))
  exact e ▸ h i

end ShiftLayer
end BMSZ.Counting.Continuation.AV.Flag
