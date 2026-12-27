import CombUnipotent.Unitary.FullRank
import CombUnipotent.Unitary.MatrixBijection

/-! # The Hom lift criterion on a fixed pair of unitary orbits -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace HomModel
open scoped TensorProduct
open Moment

variable {a : ℕ} {xs : DualPart}

theorem Maximal.hit [FiniteDimensional ℂ W] (m : Maximal Q R T N)
    (h : Isometry.Regular R) : Hit true Q R T N := by
  obtain ⟨b,L,D,_,he,ht,hn⟩ := m
  obtain ⟨z,hz⟩ := onto R b h L
  change arrow R b z = L at hz
  subst L
  have hd : D = adj Q R b z := by
    ext x
    apply Isometry.ext_left h
    intro y
    rw [← R.herm y (D x),← R.herm y (adj Q R b z x),← he,adjoint]
  subst D
  rw [target] at ht
  rw [source] at hn
  have hu := congrArg (twist R b) hn
  rw [untwist,untwist] at hu
  exact ⟨z,(smul_right_injective _ Complex.I_ne_zero ht),
    smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) hu⟩

theorem maximal_iff [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (X : Adjoint Q T) (Y : Adjoint R N)
    (ht : HasColumns T (a::xs)) (hn : HasColumns N xs) :
    Maximal Q R T N ↔ (X.read (a::xs).length).tail = Y.read xs.length :=
  (show Maximal Q R T N ↔ Hit true Q R T N from
    ⟨fun h ↦ h.hit Y.nonsingular,maximal ht hn Y.nonsingular⟩).trans (fixed X Y ht hn)

theorem tower (A : Family) {t : PUP} (ht : t.shape.colLens ≠ [])
    {x : A.Mat t} {y : A.Mat t.descend}
    (hx : A.read x = t.signData) (hy : A.read y = t.descend.signData) :
    Maximal (A.space t) (A.space t.descend) x.op y.op := by
  cases hc : t.shape.colLens with
  | nil => exact (ht hc).elim
  | cons a xs =>
    have h' : t.descend.shape.colLens = xs :=
      (shift_cols t.shape).trans (congrArg List.tail hc)
    apply maximal (a := a) (xs := xs) (hc ▸ x.shape) (h' ▸ y.shape) y.self.nonsingular
    rw [A.adjacent hc,Moment.incident_iff,A.columns,hx,hy,PUP.descend_eq]
    exact ⟨hc,rfl⟩

end HomModel

end BMSZ.TypeA.Induction
