import CombUnipotent.Cartans.RealParameterQChamber

/-! # Normalizer equivariance of both quaternionic shifts -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB RealTorus Sum
variable {t s r : ℕ} {B G : Type}
open CartanB.Langlands (N lattice_apply product_sign)
open CartanB.Langlands.Chamber (Plane plane planes plane_image planes_right direction paired
  paired_left before_product two two_left two_eq before)
namespace Chamber
variable {n : ℕ} (o : I t s r ≃ Fin n) (q : SignedPerm (I t s r))

theorem paired_covariant (axial : Bool) (g : N t s r (Fin 0)) (x : Doubled (Fin t)) :
    delta axial (roots axial o (realIncl g*q)) ((realIncl g).π (inl x)) =
      (unitSign (realIncl g) ((realIncl g).π (inl x))).val *
        delta axial (roots axial o q) (inl x) := by
  have hh := congrArg Units.val (paired_left o q g x)
  rw [Units.val_mul] at hh
  change ((paired o (realIncl g*q) _).val - 2 * (paired o (realIncl g*q) _).val)+0 =
    _ * (((paired o q x.1).val - 2 * (paired o q x.1).val)+0)
  rw [hh]
  ring

theorem covariant_C (g : N t s r (Fin 0)) : Covariant true (roots true o) (realIncl g) := by
  intro f
  funext j
  obtain ⟨i,rfl⟩ := (realIncl g).π.surjective j
  rw [lattice_apply]
  rcases i with x|(k|a)
  · exact paired_covariant o f true g x
  · exact doubled_C_left o f g k
  · exact Fin.elim0 a

open CartanSp (expand includeNormal Normal compactAxis)
variable (p : I t s 0 ≃ Fin n) (f : SignedPerm (I t s 0))
  (g : Normal (Fin t) (Fin 0) s)

theorem doubled_D (i : Plane s 0) :
    delta false (roots false p f) (plane i) =
      CartanSp.delta (CartanSp.Langlands.Chamber.roots p f) (A := Fin 0) (plane i) -
      2 * (unitSign f (plane i)).val := by
  simp only [roots,delta,Directions.twiceDelta,plane,CartanSp.delta,
    CartanSp.Langlands.Chamber.roots,CartanSp.Langlands.Chamber.compact,
    Bool.false_eq_true,↓reduceIte,sum_erase_eq_sub (mem_univ _)]
  ring

theorem doubled_D_left (i : Plane s 0) :
    delta false (roots false p (includeNormal g*f)) (plane (planes (expand g) i)) =
      delta false (roots false p f) (plane i) := by
  rw [doubled_D,doubled_D,CartanSp.Langlands.Chamber.doubled_left,
    CartanSp.Langlands.Chamber.short_left]

theorem covariant_D : Covariant false (roots false p) (includeNormal g) := by
  intro y
  funext j
  obtain ⟨i,rfl⟩ := (includeNormal g).π.surjective j
  rw [lattice_apply]
  rcases i with x|((k|a)|a)
  · exact paired_covariant p y false (expand g) x
  · change _ = (unitSign (includeNormal g) ((includeNormal g).π (compactAxis k))).val * _
    rw [CartanSp.Langlands.compact_sign,Units.val_one,one_mul]
    exact doubled_D_left p y g (inl k)
  · exact Fin.elim0 a
  · exact Fin.elim0 a

end Chamber

end BMSZ.Counting.CartanQ.Langlands
