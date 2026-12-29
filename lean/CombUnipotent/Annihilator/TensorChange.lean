import CombUnipotent.Annihilator.TensorCoordinates

/-! # The actual tensor action in any basis of its finite factor -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall TensorCoordinates
open scoped Classical

namespace Products
variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I : Type} {A : I → Fibre D.U} (P : Products T A) (f : T.F) (i : I)
  {J : Type} [Fintype J] (e : Basis J ℂ (T.obj f).V)

def tuple : (P.obj f i).V ≃ₗ[ℂ] (J → (A i).V) :=
  (P.identify f i).e.trans (changeBasis (P.basis f) e)

theorem given_coordinates (X : D.L) (v : (P.obj f i).V) :
    (P.identify f i).e ((P.obj f i).d (D.gen X) v) = fun j ↦
      (A i).d (D.gen X) ((P.identify f i).e v j) +
        collect (P.basis f) ((P.identify f i).e v)
          (((P.basis f).coord j).comp ((T.obj f).d (D.gen X))) := by
  funext j
  have coeff (k : Fin (P.n f)) :
      (A i).d (P.action f (D.gen X) j k) ((P.identify f i).e v k) =
      (if j = k then (A i).d (D.gen X) ((P.identify f i).e v k) else 0) +
        (P.basis f).coord j ((T.obj f).d (D.gen X) (P.basis f k)) • (P.identify f i).e v k := by
    rw [P.degree,map_add,LinearMap.add_apply,AlgHom.commutes]
    split
    · rfl
    · rw [map_zero,LinearMap.zero_apply]; rfl
  rw [(P.identify f i).action]
  simp only [coeff,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

theorem tuple_action (X : D.L) (v : (P.obj f i).V) (j : J) :
    P.tuple f i e ((P.obj f i).d (D.gen X) v) j =
      (A i).d (D.gen X) (P.tuple f i e v j) +
        ∑ k, e.coord j ((T.obj f).d (D.gen X) (e k)) • P.tuple f i e v k := by
  change collect (P.basis f) ((P.identify f i).e _) (e.coord j) =
    _ + collect e (P.tuple f i e v) ((e.coord j).comp ((T.obj f).d (D.gen X)))
  rw [P.given_coordinates,transport]
  exact congrArg ((A i).d (D.gen X) (P.tuple f i e v j) + ·)
    (expand (P.basis f) e ((P.identify f i).e v) _).symm

end Products
end BMSZ.Counting.Continuation.AV
