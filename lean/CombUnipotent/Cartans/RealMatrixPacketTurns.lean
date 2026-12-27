import CombUnipotent.Cartans.RealParameterTurnCount

/-! # Imaginary directions and the scalar for a standard coset vector -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G : Type} [Group G] (T : OrbitTable G) (D : T.Chambers)

open CartanB.Langlands.Chamber

def turns (w : T.ambient) (x : T.Space) :=
  let M := D x.1
  changes M.o (M.chart (w*(show T.ambient from x.2.out))) (M.chart x.2.out) M.axial

def mark (x : T.Space) := (D x.1).product x.2.out

theorem mark_sq (x : T.Space) : T.mark D x * T.mark D x = 1 :=
  (D x.1).product_sq x.2.out

theorem turns_eq (w : T.ambient) (x : T.Space) :
    (-1 : ℂ) ^ T.turns D w x = (D x.1).compare w x.2.out :=
  changes_eq _ _ _ _

theorem representative (w : T.ambient) (x : T.Space) (u : T.ambient)
    (h : QuotientGroup.mk u = x.2) :
    (-1 : ℂ) ^ T.turns D w x = (D x.1).compare w u := by
  obtain ⟨k,hk⟩ := QuotientGroup.eq.mp ((Quotient.out_eq x.2).trans h.symm)
  have he : (show T.ambient from x.2.out) * k.val = u := eq_inv_mul_iff_mul_eq.mp hk
  rw [T.turns_eq, ← he]
  exact ((D x.1).compare_lift w x.2.out k).symm

theorem turns_scalar (w : T.ambient) (x : T.Space) :
    (-1 : ℂ) ^ T.turns D w x =
      T.scalar w x * T.mark D (T.shift w x) * T.mark D x := by
  let L := (T.row x.1).line
  have hk : (show T.ambient from (L.move w x.2).out) * (L.factor w x.2).val =
      w * (show T.ambient from x.2.out) :=
    L.factor_spec w x.2
  rw [T.turns_eq]
  unfold ChamberModel.compare
  erw [← hk]
  exact congrArg (· * T.mark D x) ((D x.1).returns _ (L.factor w x.2))

theorem turns_return {w : T.ambient} {x : T.Space} (h : T.shift w x = x) :
    (-1 : ℂ) ^ T.turns D w x = (T.row x.1).line.weight x.2 w := by
  rw [T.turns_scalar,h,mul_assoc,T.mark_sq,mul_one,T.scalar_return h]

end BMSZ.Counting.Cartans.OrbitTable
