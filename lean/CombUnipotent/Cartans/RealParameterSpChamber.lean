import CombUnipotent.Cartans.RealParameterSpAction

/-! # Positive imaginary roots of type C and their compact term -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB Sum RealTorus
variable {t k : ℕ} {A B G : Type}

open CartanB.Langlands (product_sign lattice_apply)
open CartanB.Langlands.Chamber (Plane plane planes direction before_product paired paired_left
  two two_left)
namespace Chamber
variable {n : ℕ} (o : Axis t k A ≃ Fin n) (q : SignedPerm (Axis t k A))

/-- In the compact block precisely the difference roots are compact. -/
def compact (i : Plane k 0) : ℤ :=
  ∑ j ∈ univ.erase i, (direction o q false (plane i) (plane j)).val

def roots (o : Axis t k A ≃ Fin n) : Roots t k A :=
  fun f ↦
    { pair := paired o f
      short := fun i ↦ unitSign f (plane i)
      plus := fun i j ↦ direction o f true (plane i) (plane j)
      minus := fun i j ↦ direction o f false (plane i) (plane j)
      compactPair := fun _ ↦ 0
      compact := compact o f }

theorem doubled (i : Plane k 0) :
    delta (roots o q) (A := A) (plane i) =
      2 * (unitSign q (plane i)).val +
      (∑ j ∈ univ.erase i, two o q (plane i) (plane j)) - 2 * compact o q i := by
  simp only [roots,delta,Directions.twiceDelta,plane,two]
  rw [two_mul,sub_add_eq_add_sub,add_right_comm,two_mul]
  simp only [sum_erase_eq_sub (mem_univ _)]

variable (g : N t k A)

theorem short_left (i : Plane k 0) :
    unitSign (includeNormal g * q) (plane (planes (expand g) i)) = unitSign q (plane i) := by
  rcases i with j|u
  · change unitSign _ ((includeNormal g).π (compactAxis j)) = _
    rw [product_sign,compact_sign,one_mul]
    rfl
  · exact Fin.elim0 u

theorem direction_left (i j : Plane k 0) (b : Bool) :
    direction o (includeNormal g * q) b (plane (planes (expand g) i))
      (plane (planes (expand g) j)) =
        direction o q b (plane i) (plane j) := by
  have hb := before_product o q (includeNormal g) (plane i) (plane j)
  change CartanB.Langlands.Chamber.before o _ (plane (planes (expand g) i))
    (plane (planes (expand g) j)) ↔ _ at hb
  simp only [CartanB.Langlands.Chamber.direction,hb,short_left]


theorem doubled_left (i : Plane k 0) :
    delta (roots o (includeNormal g * q)) (A := A) (plane (planes (expand g) i)) =
      delta (roots o q) (A := A) (plane i) := by
  rw [doubled,doubled,short_left]
  simp only [two,compact,sum_erase_eq_sub (mem_univ _)]
  rw [← Equiv.sum_comp (planes (expand g)),← Equiv.sum_comp (planes (expand g))
    (fun j ↦ (direction o (includeNormal g * q) false
      (plane (planes (expand g) i)) (plane j)).val)]
  simp only [direction_left]

theorem covariant : Covariant (roots o) := by
  intro g f
  funext j
  obtain ⟨i,rfl⟩ := (includeNormal g).π.surjective j
  rw [lattice_apply]
  rcases i with x|((i|u)|a)
  · have hh := congrArg Units.val (paired_left o f (expand g) x)
    rw [Units.val_mul] at hh
    change ((paired o (realIncl (expand g)*f) _).val - 2*0)+0 =
      (unitSign (realIncl (expand g)) _).val * (((paired o f x.1).val - 2*0)+0)
    simpa using! hh
  · change _ = (unitSign (includeNormal g) ((includeNormal g).π (compactAxis i))).val * _
    rw [compact_sign,Units.val_one,one_mul]
    exact doubled_left o f g (inl i)
  · exact Fin.elim0 u
  · exact (mul_zero _).symm
end Chamber

end BMSZ.Counting.CartanSp.Langlands
