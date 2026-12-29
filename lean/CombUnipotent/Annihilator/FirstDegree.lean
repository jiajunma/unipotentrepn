import CombUnipotent.Annihilator.Numerator
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Vandermonde

/-! # Nonvanishing in (3.10) by the ordinary Vandermonde determinant -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

theorem separate_forms {I E : Type} [Finite I] [AddCommGroup E] [Module ℂ E]
    (v : I → Dual ℂ E) (h : Function.Injective v) :
    ∃ x : E, Function.Injective fun i ↦ v i x := by
  let J := {p : I × I // p.1 ≠ p.2}
  let f := fun j : J ↦ v j.val.1 - v j.val.2
  have hz (j : J) : ∃ x, f j x ≠ 0 := by
    by_contra! e
    exact j.prop (h (LinearMap.ext fun x ↦ sub_eq_zero.mp (e x)))
  obtain ⟨x,hx⟩ := Dual.exists_forall_ne_zero_of_forall_exists f hz
  refine ⟨x,fun i j e ↦ Classical.byContradiction fun hn ↦ ?_⟩
  exact hx ⟨(i,j),hn⟩ (sub_eq_zero.mpr e)

theorem vandermonde {I : Type} [Fintype I] (f a : I → ℂ) (hf : Function.Injective f)
    (h : ∀ i : ℕ, i < Fintype.card I → ∑ j, a j * (f j)^i = 0) :
    ∀ i, a i = 0 := by
  let e := (Fintype.equivFin I).symm
  have hv : a ∘ e = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hf.comp e.injective)
    intro i
    exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).trans (h i.val i.prop)
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun hv j

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]

theorem nonzero_at (u : R.weyl) (ν : B.Weight) (hr : R.RegularWeight ν) :
    ∃ d < Nat.card R.weyl, Z.numerator P c lam u d ν ≠ 0 := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  obtain ⟨x,hx⟩ := separate_forms (fun w : R.weyl ↦ w.val ν) (R.root_geometry.free ν hr)
  by_contra! h
  have hz := vandermonde (fun w : R.weyl ↦ w.val ν x)
    (fun v ↦ (Z.jantzen P c lam u v : ℂ)) hx fun i hi ↦
    (Z.eq_3_10 P c lam u i x ν).symm.trans (congrFun (h i hi) x)
  apply (Z.irreducible P c lam).ne_zero u
  rw [Z.expansion P c lam u]
  simp only [hz,zero_smul,Finset.sum_const_zero]

theorem first_exists (u : R.weyl) :
    ∃ d < Nat.card R.weyl, Z.FirstDegree P c lam u d := by
  obtain ⟨p,hr,_⟩ := Q.regular lam R.root_geometry
  obtain ⟨k,hk,he⟩ := Z.nonzero_at P c lam u _ hr
  have h : ∃ d, ∃ ν, Z.numerator P c lam u d ν ≠ 0 := ⟨k,_,he⟩
  refine ⟨Nat.find h,lt_of_le_of_lt (Nat.find_min' h ⟨_,he⟩) hk,?_,Nat.find_spec h⟩
  intro m hm ν
  exact not_ne_iff.mp (fun e ↦ Nat.find_min h hm ⟨ν,e⟩)

def order (u : R.weyl) : ℕ := (Z.first_exists P c lam u).choose

theorem first (u : R.weyl) : Z.FirstDegree P c lam u (Z.order P c lam u) :=
  (Z.first_exists P c lam u).choose_spec.2

theorem first_unique {u : R.weyl} {d : ℕ} (h : Z.FirstDegree P c lam u d) :
    Z.order P c lam u = d := by
  have e := Z.first P c lam u
  obtain ⟨x,hx⟩ := h.2
  obtain ⟨y,hy⟩ := e.2
  exact le_antisymm (le_of_not_gt fun he ↦ hx (e.1 d he x))
    (le_of_not_gt fun he ↦ hy (h.1 _ he y))

end Standards
end BMSZ.Counting.Continuation.AV
