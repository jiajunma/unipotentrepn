import CombUnipotent.Howe.CenterTriangle

/-!
# The Cartan sign in the even orthogonal triangle

The reflected generator is the last one in the chosen coordinates.
The orthogonal half-sum has zero entry there. No choice of a
square root is required.
-/

noncomputable section
namespace BMSZ.Howe.CenterIndex
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Module BMSZ.AC BMSZ.Howe.JointTest
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  {m : ℕ} (o : Orthogonal Q m) (i : Fin m)

theorem first_switch (hm : Even m) (hi : i.val + 1 = m/2) (a : Fin (m/2))
    (ha : a.val ≠ i.val) : switch i (first a) = first a := by
  obtain ⟨k,hk⟩ := hm
  have h : first a ≠ i := fun e ↦ ha (congrArg (@Fin.val m) e)
  have h' : first a ≠ i.rev := by
    simp only [ne_eq,Fin.ext_iff,Fin.val_rev,first]
    omega
  simp [switch,Equiv.swap_apply_def,h,h']

open Theory.GoodOscillator

variable {B : Type} [Ring B] [Algebra ℂ B] {g : Submodule ℂ B}
  {k : matrixLie Q →ₗ[ℂ] B} {T : Triangle g (m/2)}
  (a : OrthogonalChart o k T) (hm : Even m) (hi : i.val + 1 = m/2)
  (hε : Q.ε = 1) (x y : T.torus) (X : matrixLie Q) (hx : k X = x.val)
  (hy : k (Isometry.adjoint (swapLines o i) X) = y.val)
include a hm hi hε hx hy

theorem sign_coord (j : Fin (m/2)) :
    T.coordinates y j = if j.val = i.val then -T.coordinates x j else T.coordinates x j := by
  rw [a.coords _ _ hy,a.coords _ _ hx,interchange_entry]
  split_ifs with hj
  · rw [show first j = i from Fin.ext hj,show switch i i = i.rev by simp [switch]]
    simpa using reflected_entry o hε X i.rev i.rev
  rw [first_switch i hm hi j hj]

theorem sign_weight (l : List ℂ) (hl : l.length + 1 = m/2) (t : ℂ) :
    T.weight (l ++ [t]) y - T.rho y = T.weight (l ++ [-t]) x - T.rho x := by
  rw [Triangle.weight,Triangle.weight,a.rho,a.rho,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [sign_coord o i a hm hi hε x y X hx hy]
  by_cases hj : j.val = i.val
  · have he : j.val = l.length := by omega
    have hm' : (m:ℂ)/2 - 1 - j.val = 0 := by
      obtain ⟨d,hd⟩ := hm
      have h : m = 2 * (1 + j.val) := by omega
      rw [congrArg (fun b : ℕ ↦ (b:ℂ)) h]
      push_cast
      ring
    rw [hm',ite_eq_left hj]
    simp [List.getD_eq_getElem?_getD,he]
  have hj' : j.val < l.length := by omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,hj,hj']

end BMSZ.Howe.CenterIndex
