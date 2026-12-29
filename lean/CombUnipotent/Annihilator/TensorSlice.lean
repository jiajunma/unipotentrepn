import CombUnipotent.Annihilator.TensorFlag
import CombUnipotent.Annihilator.ShiftLayer

/-! # Each triangular tensor layer is a shifted copy of the second factor -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall TensorCoordinates
open scoped Classical

namespace Products
variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I : Type} {A : I → Fibre D.U} (P : Products T A) (f : T.F) (i : I)
  {n : ℕ} (e : Basis (Fin n) ℂ (T.obj f).V) (w : Fin n → B.Weight)
variable (h : ∀ H : B.h, Triangular e ((T.obj f).d (D.gen H.val)) (fun a ↦ w a H))

include h in
theorem prefix_stable (k : ℕ) : B.CartanStable (P.obj f i) (P.prefix f i e k) := by
  intro H v hv j hj
  have le := P.prefix_le f i e (show k ≤ j.val + 1 by omega)
  rw [P.leading_coord f i e w H (h H) j v (le hv),hv j hj,map_zero,smul_zero,add_zero]

def coord_layer (h : ∀ H : B.h, Triangular e ((T.obj f).d (D.gen H.val)) (fun a ↦ w a H))
    (j : Fin n) :
    Flag.ShiftLayer (P.obj f i) (A i) (P.prefix f i e j.val)
      (P.prefix f i e (j.val+1)) (w j) where
  stable := P.prefix_stable f i e w h _
  q := (LinearMap.proj j).comp ((P.tuple f i e).toLinearMap.comp (P.prefix f i e (j.val+1)).subtype)
  surj := by
    intro y
    let v := (P.tuple f i e).symm (Pi.single j y)
    have he : P.tuple f i e v = Pi.single j y := (P.tuple f i e).apply_symm_apply _
    have hv : v ∈ P.prefix f i e (j.val+1) := by
      intro k hk
      have hn : k ≠ j := by omega
      rw [he,Pi.single_eq_of_ne hn]
    refine ⟨⟨v,hv⟩,?_⟩
    change P.tuple f i e v j = y
    rw [he,Pi.single_eq_same]
  kernel := by
    intro v
    constructor
    · intro hz k hk
      by_cases he : k = j
      · subst k; exact hz
      exact v.prop k (by omega)
    · exact fun hv ↦ hv j le_rfl
  action H v := P.leading_coord f i e w H (h H) j v.val v.prop

end Products
end BMSZ.Counting.Continuation.AV
