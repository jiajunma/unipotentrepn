import CombUnipotent.Unitary.Read
import CombUnipotent.Orbit.StringFamily

/-! # Unitary Jordan strings with arbitrary primitive signatures -/

noncomputable section

namespace BMSZ.TypeA.Induction.String
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.StringSpace
open BMSZ.Orbit.OrthogonalFamily Module LinearMap
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Q : Hermitian V} {n l : ℕ}

/-- The antidiagonal form on the chain of length n+1. -/
def chain (Q : Hermitian V) (n : ℕ) : Hermitian (Fin (n+1) → V) where
  B x y := ∑ i, Q.B (x i) (y i.rev)
  add x y z := by simp [Q.add,Finset.sum_add_distrib]
  smul a x z := by simp [Q.smul,Finset.mul_sum]
  herm x y := by
    rw [map_sum,← sum_rev]
    simp [Q.herm]

theorem pairing (x y : Fin (n+1) → V) :
    (chain Q n).B x y = ∑ i, Q.B (x i) (y i.rev) := rfl

theorem probe (x : Fin (n+1) → V) (i : Fin (n+1)) (y : V) :
    (chain Q n).B x (slot i.rev y) = Q.B (x i) y := by
  rw [pairing,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [slot]
  intro j _ hj
  simp [slot,hj]

theorem shifted (x y : Fin (n+1) → V) :
    (chain Q n).B (shift n x) y = (chain Q n).B x (shift n y) := by
  rw [pairing,pairing,Fin.sum_univ_castSucc,Fin.sum_univ_succ
    (fun i ↦ Q.B (x i) (shift n y i.rev))]
  simp only [last,Fin.rev_zero,Hermitian.zero_left,Hermitian.zero_right,zero_add,add_zero,
    Fin.rev_succ,Fin.rev_castSucc,StringSpace.cast]

theorem adjoint (hn : ∀ x, (∀ y, Q.B x y = 0) → x = 0) (n : ℕ) :
    Adjoint (chain Q n) (shift n) where
  nonsingular x hx := by
    funext i
    apply hn
    intro y
    rw [← probe]
    exact hx _
  adj := shifted

theorem endpoint_form (x y : V) :
    (chain Q n).B ((shift n ^ n) (slot (Fin.last n) x)) (slot (Fin.last n) y) = Q.B x y := by
  rw [ends]
  simpa [slot] using probe (Q := Q) (slot (0 : Fin (n+1)) x) 0 y

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] (D : ∀ i, Hermitian (M i))

def orthogonal : Hermitian (∀ i, M i) where
  B x y := ∑ i, (D i).B (x i) (y i)
  add x y z := by simp [Hermitian.add,Finset.sum_add_distrib]
  smul a x z := by simp [Hermitian.smul,Finset.mul_sum]
  herm x y := by simp [map_sum,Hermitian.herm]

theorem single (x : ∀ i, M i) (i : ι) (y : M i) :
    (orthogonal D).B x (Pi.single i y) = (D i).B (x i) y := by
  change ∑ j, (D j).B (x j) (Pi.single i y j) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ hj
  rw [Pi.single_eq_of_ne hj,Hermitian.zero_right]

theorem sum_adj (A : ∀ i, Module.End ℂ (M i)) (h : ∀ i, Adjoint (D i) (A i)) :
    Adjoint (orthogonal D) (sumMap A) where
  nonsingular x hx := by
    funext i
    apply (h i).nonsingular
    intro y
    rw [← single]
    exact hx _
  adj x y :=
    Finset.sum_congr rfl fun i _ ↦ (h i).adj (x i) (y i)

end BMSZ.TypeA.Induction.String
