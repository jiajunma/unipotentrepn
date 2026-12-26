import CombUnipotent.Unitary.Incidence

/-! # Recover the signed diagram on the middle quotient of an actual unitary flag -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Finset

open Module LinearMap
open scoped ComplexConjugate
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}
variable {P : Submodule ℂ V} {π : V →ₗ[ℂ] W}
  {X : Adjoint Q T} {Y : Adjoint R N} {xs bs : DualPart}

namespace Flag
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  (D : Flag X Y P π) (hb : bs.SortedGE) (hgl : HasColumns (T.restrict D.stable) bs)
  (hc : HasColumns T (glRaw xs bs)) (hn : HasColumns N xs)

include hb hgl hc hn in
theorem induced :
    X.read (glRaw xs bs).length ∈ support (Y.read xs.length) bs := by
  rw [signed_support_iff hb]
  refine ⟨by rw [X.shape hc,Y.shape hn],?_⟩
  intro i j
  rw [X.read_power hc.kill,Y.read_power hn.kill]
  exact D.bounds hgl i j

include hb hgl hc hn in
theorem middle_rows :
    recover (X.read (glRaw xs bs).length) bs = Y.read xs.length :=
  erase_all (D.induced hb hgl hc hn)

include hb hgl hc hn in
theorem signature :
    Q.indices ⊤ = addPair (R.indices ⊤) bs.sum := by
  have ht := support_signature (D.induced hb hgl hc hn)
  rw [← powers_zero,← powers_zero (Y.read _),X.read_power hc.kill,Y.read_power hn.kill] at ht
  exact ht

end Flag

/-- This statement depends only on the conjugacy-invariant signed
pairs, with no reference to a particular choice of flag. -/
def Occurs (bs : DualPart) (E F : SYD) : Prop :=
  ∃ (V W : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : AddCommGroup W) (_ : Module ℂ W)
    (_ : FiniteDimensional ℂ V) (_ : FiniteDimensional ℂ W)
    (Q : Hermitian V) (R : Hermitian W) (T : Module.End ℂ V) (N : Module.End ℂ W)
    (X : Adjoint Q T) (Y : Adjoint R N) (P : Submodule ℂ V) (π : V →ₗ[ℂ] W)
    (D : Flag X Y P π) (xs : DualPart),
    HasColumns (T.restrict D.stable) bs ∧ HasColumns T (glRaw xs bs) ∧ HasColumns N xs ∧
    X.read (glRaw xs bs).length = F ∧ Y.read xs.length = E

theorem Occurs.mem {E F : SYD} (h : Occurs bs E F) (hb : bs.SortedGE) : F ∈ support E bs := by
  obtain ⟨V,W,_,_,_,_,_,_,Q,R,T,N,X,Y,P,π,D,xs,hgl,hc,hn,rfl,rfl⟩ := h
  exact D.induced hb hgl hc hn

end BMSZ.TypeA.Induction
