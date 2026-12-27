import CombUnipotent.Cartans.RealMatrixConjugate
import CombUnipotent.Cartans.RealMatrixNormalForm

/-! # Classification of orthogonal Cartans given paired weight lines -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum FormData

variable {I : Type} [Fintype I] (D : FormData I) {p q : ℕ}
  (h : D.space.gradingSignature = (p,q))

namespace EvenCartan
open CartanD
include h in
theorem classify (ha : ∀ i, D.partner i ≠ i) :
    ∃! x : Shape p q, conjugate D (standard x) (spectrum D) (diagonal x) := by
  let _ : LinearOrder I := LinearOrder.lift' _ (Fintype.equivFin I).injective
  obtain ⟨P⟩ : Nonempty (Parts D) := ⟨parts D⟩
  obtain ⟨hc,hs⟩ := P.standard_even ha
  obtain ⟨hp,hq⟩ := Prod.mk.inj (hs.symm.trans h)
  let x : Shape p q := ⟨P.t,P.a,P.s,P.r,hp,hq⟩
  have hx : conjugate D (standard x) (spectrum D) (diagonal x) := hc
  refine ⟨x,hx,?_⟩
  intro y hy
  exact (distinct y x).mp (hy.symm.trans hx)
end EvenCartan

namespace OddCartan
open CartanB (Cartan)
open CartanB.Langlands (standard positive)
open Parts

theorem identify (t a s r : ℕ) (u : Bool) (hp : 2*t+a+2*r+(if u then 1 else 0) = p)
    (hq : 2*t+a+2*s+(if u then 0 else 1) = q) :
    ∃ x : Cartan p q, x.t = t ∧ x.a = a ∧
      (CartanB.compact p q x).s = s ∧ (CartanB.compact p q x).r = r ∧ positive x = u := by
  let x : Cartan p q := ⟨t,a,by omega,by omega⟩
  refine ⟨x,rfl,rfl,?_,?_,?_⟩
  · change (q-(2*t+a))/2 = s
    cases u <;> simp at hq <;> omega
  · change (p-(2*t+a))/2 = r
    cases u <;> simp at hp <;> omega
  · change ((p-(2*t+a)) % 2 == 1) = u
    cases u <;> simp at hp ⊢ <;> omega

include h in
theorem classify (ha : ∃! i, D.partner i = i) :
    ∃! x : Cartan p q, conjugate D (standard x) (spectrum D) (diagonal x) := by
  let _ : LinearOrder I := LinearOrder.lift' _ (Fintype.equivFin I).injective
  obtain ⟨i,hi,hu⟩ := ha
  obtain ⟨P⟩ : Nonempty (Parts D) := ⟨parts D⟩
  obtain ⟨hc,hs⟩ := P.standard_odd hi hu
  obtain ⟨hp,hq⟩ := Prod.mk.inj (hs.symm.trans h)
  obtain ⟨x,ht,ha,h₁,h₂,h₃⟩ := identify P.t P.a P.s P.r (residual D i) hp hq
  have hx : conjugate D (standard x) (spectrum D) (diagonal x) := by
    rw [standard,diagonal,ht,ha,h₁,h₂,h₃]
    exact hc
  refine ⟨x,hx,?_⟩
  intro y hy
  exact (distinct y x).mp (hy.symm.trans hx)
end OddCartan

end BMSZ.Counting.RealMatrix.Change
