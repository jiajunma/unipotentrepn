import CombUnipotent.Cartans.BStabilizer
import CombUnipotent.Specht.CartanSignD
import CombUnipotent.Cartans.Sources

/-! # The imaginary root product and character of the two type B sources -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Roots

variable {T A : Type} {t u c d l s r : ℕ}

/-- The pair root maps to the sum root on the image pair with this direction,
including when the indexing set is itself a sum. -/
theorem complex_direction (g : H T) (a : Doubled T → ℂ) (i : T) :
    g.val.ε (i,false) * a (g.val.π (i,false)) + g.val.ε (i,true) * a (g.val.π (i,true)) =
      g.val.ε (i,false) * (a (onPairs T g i,false) + a (onPairs T g i,true)) := by
  have hf : g.val.π (i,false) = (onPairs T g i,(g.val.π (i,false)).2) :=
    Prod.ext (pair_index g (i,false)) rfl
  have ht : g.val.π (i,true) = (onPairs T g i,!(g.val.π (i,false)).2) :=
    Prod.ext (pair_index g (i,true)) (other_bit g i)
  rw [ht,(mem_H.mp g.property).2 (i,true)]
  conv_lhs => lhs; rhs; arg 1; rw [hf]
  cases (g.val.π (i,false)).2 <;> simp [mul_add, add_comm]

/-- Positive short roots contribute their coordinate signs. The long roots
include those between compact planes of different signatures. -/
def compactB {m : ℕ} (g : SignedPerm (Fin m)) : ℂ :=
  compactSign g * ∏ i, g.ε i

theorem compactB_blocks (x : SignedPerm (Fin s)) (y : SignedPerm (Fin r)) :
    compactB (block finSumFinEquiv (x,y)) = Wreath.factor true true x * Wreath.factor true true y := by
  change compactSign _ * parity (rename finSumFinEquiv (blocks (x,y))) =
    barSign x * parity x * (barSign y * parity y)
  rw [compact_blocks,parity_rename,blocks_parity]
  ring

def imaginary [Fintype T] (w : RealWeyl T A (Fin s) (Fin r)) : ℂ :=
  (∏ i, w.1.1.1.val.ε (i,false)) * compactB (block finSumFinEquiv (w.1.2,w.2))

theorem imaginary_eq [Fintype T] (w : RealWeyl T A (Fin s) (Fin r)) :
    imaginary w = eta w.1.1.1 * (Wreath.factor true true w.1.2 * Wreath.factor true true w.2) := by
  rw [imaginary,compactB_blocks,eta_apply]

def imaginaryChar (T A : Type) [Fintype T] (s r : ℕ) :
    RealWeyl T A (Fin s) (Fin r) →* ℂ where
  toFun := imaginary
  map_one' := by rw [imaginary_eq]; simp
  map_mul' x y := by simp only [imaginary_eq,Prod.fst_mul,Prod.snd_mul,map_mul]; ring

abbrev bad (t c d : ℕ) := Cartans.badSource .B (t,(),(c,d))

abbrev good (u l s r : ℕ) := Cartans.bSource (u,(s,r),l)

abbrev Parts (t u c d l s r : ℕ) :=
  Factors (Fin t) (Fin u) (Fin c) (Fin d) (Fin l) (Fin s) (Fin r)

/-- The source characters are those already used to compute the two multiplicities. -/
theorem imaginary_inducing (x : Parts t u c d l s r) :
    imaginary (includeFactors x) = (bad t c d).χ x.1 * (good u l s r).χ x.2 := by
  rw [imaginary_eq]
  change eta (joinPairs _ _ (x.1.1.1,x.2.1.1.1)) *
      (Wreath.factor true true x.2.1.2 * Wreath.factor true true x.2.2) =
    (eta x.1.1.1 * (1*1) * (1*1)) * (eta x.2.1.1.1 * 1 *
      Wreath.factor true true x.2.1.2 * Wreath.factor true true x.2.2)
  rw [eta_joinPairs]
  ring

end BMSZ.Counting.CartanB
