import CombUnipotent.Annihilator.TensorChange
import CombUnipotent.Annihilator.TraceFlag

/-! # A filtration by prefixes of the triangular basis -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall TensorCoordinates
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I : Type} {A : I → Fibre D.U} (P : Products T A) (f : T.F) (i : I)
  {n : ℕ} (e : Basis (Fin n) ℂ (T.obj f).V) (w : Fin n → B.Weight)

/-- Only coordinates with index strictly below k are allowed. -/
def Products.prefix (k : ℕ) : Submodule ℂ (P.obj f i).V where
  carrier := {v | ∀ j : Fin n, k ≤ j.val → P.tuple f i e v j = 0}
  zero_mem' j _ := by simp
  add_mem' := fun {v u} hv hu j hj ↦ by rw [map_add,Pi.add_apply,hv j hj,hu j hj,add_zero]
  smul_mem' := fun c _ hv j hj ↦ by rw [map_smul,Pi.smul_apply,hv j hj,smul_zero]

namespace Products

theorem prefix_zero : P.prefix f i e 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  exact (P.tuple f i e).injective (by rw [map_zero]; exact funext fun j ↦ hx j (Nat.zero_le _))

theorem prefix_full : P.prefix f i e n = ⊤ :=
  top_unique fun _ _ j hj ↦ (j.isLt.not_ge hj).elim

theorem prefix_le {k l : ℕ} (h : k ≤ l) : P.prefix f i e k ≤ P.prefix f i e l :=
  fun _ hv j hj ↦ hv j (h.trans hj)

/-- Reading the leading nonzero coordinate of an upper triangular matrix. -/
theorem leading_coord (H : B.h)
    (h : Triangular e ((T.obj f).d (D.gen H.val)) (fun a ↦ w a H)) (j : Fin n)
    (v : (P.obj f i).V) (hv : v ∈ P.prefix f i e (j.val+1)) :
    P.tuple f i e ((P.obj f i).d (D.gen H.val) v) j =
      (A i).d (D.gen H.val) (P.tuple f i e v j) + w j H • P.tuple f i e v j := by
  let x := (T.obj f).d (D.gen H.val)
  have van (k : Fin n) (hk : k ≤ j) : e.coord j (x (e k) - w k H • e k) = 0 := by
    by_contra hz
    exact hk.not_gt ((e.mem_span_image.mp (h k)) (Finsupp.mem_support_iff.mpr hz))
  rw [P.tuple_action,Finset.sum_eq_single j]
  · have hd : e.coord j (x (e j)) = w j H := by
      simpa [Basis.coord_apply,sub_eq_zero] using van j le_rfl
    unfold x at hd
    rw [hd]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hz : e.coord j (x (e k)) = 0 := by
        simpa [Basis.coord_apply,hk] using van k hlt.le
      unfold x at hz
      rw [hz,zero_smul]
    · rw [hv k hgt,smul_zero]
  · exact fun hj ↦ (hj (Finset.mem_univ _)).elim

end Products
end BMSZ.Counting.Continuation.AV
