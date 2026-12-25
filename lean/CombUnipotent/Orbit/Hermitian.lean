import CombUnipotent.Orbit.Primitive
import Mathlib.Tactic.Linarith

/-!
# Inertia on complex subspaces

Degenerate Hermitian forms occur on every kernel level. We work in
the ambient space and maximize dimensions of definite subspaces.
-/

noncomputable section

namespace BMSZ.Orbit

open Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Linear in the first variable, as in §4.1. -/
structure Hermitian (V : Type*) [AddCommGroup V] [Module ℂ V] where
  B : V → V → ℂ
  add : ∀ x y z, B (x+y) z = B x z + B y z
  smul : ∀ (a : ℂ) x y, B (a • x) y = a * B x y
  herm : ∀ x y, conj (B x y) = B y x

namespace Hermitian

variable (Q : Hermitian V)

theorem add_right (x y z : V) : Q.B x (y+z) = Q.B x y + Q.B x z := by
  rw [← Q.herm (y+z),Q.add,map_add,Q.herm,Q.herm]

theorem smul_right (c : ℂ) (x y : V) : Q.B x (c • y) = conj c * Q.B x y := by
  rw [← Q.herm (c • y),Q.smul,map_mul,Q.herm]

@[simp] theorem zero_left (y : V) : Q.B 0 y = 0 := by
  simpa using Q.smul 0 y y

@[simp] theorem zero_right (x : V) : Q.B x 0 = 0 := by rw [← Q.herm,Q.zero_left,map_zero]

theorem swap_zero {x y : V} (he : Q.B x y = 0) : Q.B y x = 0 := by
  rw [← Q.herm,he,map_zero]

def left (x : V) : V →ₗ[ℂ] ℂ where
  toFun v := Q.B v x
  map_add' v w := Q.add v w x
  map_smul' c v := Q.smul c v x

/-- The real value of the form on the diagonal. -/
def val (x : V) : ℝ := (Q.B x x).re

@[simp] theorem val_zero : Q.val 0 = 0 := by simp [val]

theorem val_add {x y : V} (h : Q.B x y = 0) : Q.val (x+y) = Q.val x + Q.val y := by
  simp [val,Q.add,Q.add_right,h,Q.swap_zero h]

theorem val_smul (c : ℂ) (x : V) : Q.val (c • x) = Complex.normSq c * Q.val x := by
  rw [val,Q.smul,Q.smul_right,← mul_assoc,Complex.mul_conj,Complex.re_ofReal_mul]
  rfl

def perp (P : Submodule ℂ V) : Submodule ℂ V where
  carrier := {x | ∀ y ∈ P, Q.B x y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z hz
    rw [Q.add,hx z hz,hy z hz,add_zero]
  smul_mem' := by
    intro c x hx y hy
    rw [Q.smul,hx y hy,mul_zero]

def rad (P : Submodule ℂ V) : Submodule ℂ V := P ⊓ Q.perp P

def Definite (δ : ℝ) (P : Submodule ℂ V) : Prop :=
  ∀ x ∈ P, x ≠ 0 → 0 < δ * Q.val x

def index (δ : ℝ) (P : Submodule ℂ V) : ℕ := by
  classical
  exact Nat.findGreatest (fun n ↦ ∃ D : Submodule ℂ V, D ≤ P ∧ Q.Definite δ D ∧ finrank ℂ D = n)
    (finrank ℂ P)

def indices (P : Submodule ℂ V) : Signs := (Q.index 1 P,Q.index (-1) P)

variable {Q} {δ : ℝ} {P S T : Submodule ℂ V}

theorem Definite.ne {x : V} (h : Q.Definite δ P) (hx : x ∈ P) (he : Q.B x x = 0) :
    x = 0 := by
  by_contra hn
  simpa [val,he] using h x hx hn

theorem Definite.span {x : V} (h : 0 < δ * Q.val x) : Q.Definite δ (ℂ ∙ x) := by
  intro v hv hn
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hc : c ≠ 0 := by rintro rfl; simp at hn
  rw [val_smul,mul_left_comm]
  exact mul_pos (Complex.normSq_pos.mpr hc) h

theorem Definite.nonneg (h : Q.Definite δ P) {x : V} (hx : x ∈ P) :
    0 ≤ δ * Q.val x := by
  by_cases he : x = 0
  · simp [he]
  · exact (h _ hx he).le

theorem Definite.sum (ha : Q.Definite δ S) (hb : Q.Definite δ T) (ho : S ≤ Q.perp T) :
    Q.Definite δ (S ⊔ T) := by
  intro v hv hn
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [Q.val_add (ho hx y hy),mul_add]
  by_cases he : x = 0
  · subst x; simpa using hb _ hy (by simpa using hn)
  · exact add_pos_of_pos_of_nonneg (ha _ hx he) (hb.nonneg hy)

theorem Definite.disjoint (h : Q.Definite δ S) (ho : S ≤ Q.perp T) : Disjoint S T :=
  Submodule.disjoint_def.mpr fun _ hx hy ↦ h.ne hx (ho hx _ hy)

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem index_witness (Q : Hermitian V) (δ : ℝ) (S : Submodule ℂ V) :
    ∃ P : Submodule ℂ V, P ≤ S ∧ Q.Definite δ P ∧ finrank ℂ P = Q.index δ S := by
  classical
  apply Nat.findGreatest_spec (P := fun n ↦ ∃ P : Submodule ℂ V, P ≤ S ∧ Q.Definite δ P ∧ finrank ℂ P = n)
    (Nat.zero_le (finrank ℂ S))
  exact ⟨⊥,bot_le,fun _ h hn ↦ False.elim (hn h),finrank_bot _ _⟩

theorem Definite.bound (h : Q.Definite δ P) (hs : P ≤ S) :
    finrank ℂ P ≤ Q.index δ S := by
  classical
  exact Nat.le_findGreatest (Submodule.finrank_mono hs) ⟨P,hs,h,rfl⟩

theorem frame_spec (Q : Hermitian V) (δ : ℝ) (S : Submodule ℂ V) :
    IsGreatest {r : ℕ | ∃ f : (Fin r → ℂ) →ₗ[ℂ] V, (∀ z, f z ∈ S) ∧
      ∀ z, z ≠ 0 → 0 < δ * Q.val (f z)} (Q.index δ S) := by
  constructor
  · obtain ⟨P,hs,hp,he⟩ := Q.index_witness δ S
    let g := LinearEquiv.ofFinrankEq (Fin (Q.index δ S) → ℂ) P
      (by rw [finrank_pi,Fintype.card_fin,he])
    refine ⟨P.subtype.comp g.toLinearMap,fun z ↦ hs (g z).property,fun z hz ↦
      hp _ (g z).property ?_⟩
    intro h0
    exact hz (g.injective (by rw [map_zero]; exact Subtype.ext h0))
  · rintro n ⟨f,hf,hp⟩
    have hh : Function.Injective f := ker_eq_bot.mp <| eq_bot_iff.mpr fun z hz ↦ by
      by_contra hn
      exact (hp z hn).ne (by simp [mem_ker.mp hz])
    have hd : Q.Definite δ (range f) := by
      rintro _ ⟨z,rfl⟩ hn
      exact hp _ (by rintro rfl; simp at hn)
    have hb := hd.bound (show range f ≤ S by rintro _ ⟨z,rfl⟩; exact hf z)
    rwa [LinearMap.finrank_range_of_inj hh,finrank_pi,Fintype.card_fin] at hb

end Hermitian
end BMSZ.Orbit
