import CombUnipotent.Annihilator.CoproductMatrix
import CombUnipotent.Annihilator.StableHighest

/-! # Borel local finiteness for the constructed tensor product -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {n : ℕ} {M N : Fibre D.U}

namespace Arrays
variable (e : Basis (Fin n) ℂ M.V) (N)

theorem diagonal_vector (X : D.L) (v : Fin n → N.V) (i : Fin n) :
    (tensor (diagonalAction e) N).d (D.gen X) v i =
      N.d (D.gen X) (v i) + ∑ j, e.coord i (M.d (D.gen X) (e j)) • v j := by
  have hc (j : Fin n) :
      N.d (diagonalAction e (D.gen X) i j) (v j) =
      (if i = j then N.d (D.gen X) (v j) else 0) +
        e.coord i (M.d (D.gen X) (e j)) • v j := by
    rw [diagonal_degree,map_add,LinearMap.add_apply,AlgHom.commutes]
    split
    · rfl
    · rw [map_zero,LinearMap.zero_apply]; rfl
  change action N (diagonalAction e (D.gen X)) v i = _
  rw [act]
  simp only [hc,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem diagonal_local (h : B.LocallyFinite N) :
    B.LocallyFinite (tensor (diagonalAction e) N) := by
  intro v
  obtain ⟨W,hw,hv,hs⟩ := Flag.finite_borel h (Finset.univ.image v)
  let S : Submodule ℂ (Fin n → N.V) :=
    { carrier := {x | ∀ i, x i ∈ W}
      zero_mem' := fun _ ↦ W.zero_mem
      add_mem' := fun {x y} hx hy i ↦ W.add_mem (hx i) (hy i)
      smul_mem' := fun a _ hx i ↦ W.smul_mem a (hx i) }
  refine ⟨S,?_,fun i ↦ hv _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),?_⟩
  · let g : S →ₗ[ℂ] (Fin n → W) := {
      toFun x i := ⟨x.val i,x.prop i⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.iff_fg.mp (FiniteDimensional.of_injective g fun x y he ↦
      Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun he i)))
  intro H x hx i
  rw [diagonal_vector]
  exact W.add_mem (hs H _ (hx i)) (W.sum_mem fun j _ ↦ W.smul_mem _ (hx j))

end Arrays
end BMSZ.Counting.Continuation.AV
