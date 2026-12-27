import CombUnipotent.Specht.CartanStabilizerD
import CombUnipotent.CountingProof.CartanPair
import Mathlib.GroupTheory.Perm.Fin

/-! # The imaginary sign of a type D Cartan with compact and complex blocks -/

noncomputable section

namespace BMSZ.Counting.Wreath.TypeD
open Equiv Finset SignedPerm Paired Roots OAI.Saxl
open scoped Classical

variable {t m : ℕ}

/-- Coordinates on a complex pair are ordered so that its imaginary root is the sum. -/
theorem pair_sum (g : H (Fin t)) (a : Doubled (Fin t) → ℂ) (i : Fin t) :
    let j := (g.val.π (i,false)).1
    g.val.ε (i,false) * a (g.val.π (i,false)) + g.val.ε (i,true) * a (g.val.π (i,true)) =
      g.val.ε (i,false) * (a (j,false) + a (j,true)) := by
  obtain ⟨p,hp⟩ := (mem_H.mp g.prop).1
  have he : g.val.π (i,true) = ((g.val.π (i,false)).1, !(g.val.π (i,false)).2) :=
    Prod.ext ((hp (i,true)).trans (hp (i,false)).symm) (other_bit g i)
  rw [he, (mem_H.mp g.prop).2 (i,true)]
  rcases g.val.π (i,false) with ⟨j,_|_⟩ <;> simp [mul_add, add_comm]

/-- Leading coefficient of the image of eᵢ ± eⱼ, with i < j. -/
def direction (g : SignedPerm (Fin m)) (i j : Fin m) (plus : Bool) : ℂ :=
  if g.π i < g.π j then g.ε i else if plus then g.ε j else -g.ε j

theorem direction_pair (g : SignedPerm (Fin m)) (i j : Fin m) :
    direction g i j true * direction g i j false = if g.π i < g.π j then 1 else -1 := by
  by_cases h : g.π i < g.π j <;> simp [direction, h, g.sq]

/-- The root product includes roots joining planes of opposite signatures. -/
def compactSign (g : SignedPerm (Fin m)) : ℂ :=
  ∏ j, ∏ i ∈ Iio j, direction g i j true * direction g i j false

theorem compact_sign (g : SignedPerm (Fin m)) : compactSign g = barSign g := by
  change compactSign g = signC g.π
  rw [signC_def, Perm.sign_eq_prod_prod_Iio]
  simp only [compactSign, direction_pair]
  simp [apply_ite]

variable {s r c d : ℕ}

theorem compact_blocks (x : SignedPerm (Fin s)) (y : SignedPerm (Fin r)) :
    compactSign (block finSumFinEquiv (x,y)) = barSign x * barSign y := by
  rw [compact_sign]
  change signC (finSumFinEquiv.permCongr (Perm.sumCongr x.π y.π)) = signC x.π * signC y.π
  rw [signC_def, Perm.sign_permCongr, Perm.sign_sumCongr, Units.val_mul, Int.cast_mul]
  rfl

/-- Product of the signs of the positive imaginary roots in the real Weyl model. -/
def imaginaryProduct {K : Type} (x : Normalizer t s r K) : ℂ :=
  (∏ i, x.1.val.ε (i,false)) * compactSign (block finSumFinEquiv x.2.1)

theorem imaginary_inducing (x : Factors false t s r c d) :
    imaginaryProduct (merge t s r c d x) = inducing false t s r c d x := by
  change eta x.1 * compactSign (block finSumFinEquiv (x.2.1.1, x.2.1.2)) = _
  rw [compact_blocks]
  simp [inducing, pairChar]

end BMSZ.Counting.Wreath.TypeD
