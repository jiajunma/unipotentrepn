import CombUnipotent.Cartans.RealMatrixRealization

/-! # Classifying orthogonal Cartans from the natural weights of a real Cartan algebra -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open FormData Change
variable {C : ClassicalSpace V} (he : C.ε = 1) (hd : C.d = 1)
  {p q : ℕ} (hs : C.gradingSignature = (p,q))

def TypeD (H : Subgroup (V ≃ₗ[ℂ] V)) (C : ClassicalSpace V) (x : CartanD.Shape p q) :=
  realizes C H (EvenCartan.standard x) (EvenCartan.diagonal x)

def TypeB (H : Subgroup (V ≃ₗ[ℂ] V)) (C : ClassicalSpace V) (x : CartanB.Cartan p q) :=
  realizes C H (CartanB.Langlands.standard x) (OddCartan.diagonal x)

section
open Lines
omit [FiniteDimensional ℂ V]
variable {X : End ℂ V}
theorem even_presentation {a t s r : ℕ} (P : Presentation C X (paired t s r (Fin a))) :
    realizes C (centralizer C {X}) (paired t s r (Fin a)) (torus t s r (Fin a)) :=
  P.realization (maximal_even _ _ _ _)

theorem odd_presentation {a t s r : ℕ} {u : Bool} (P : Presentation C X (odd t s r (Fin a) u)) :
    realizes C (centralizer C {X}) (odd t s r (Fin a) u) (augmented t s r (Fin a)) :=
  P.realization (maximal_odd _ _ _ _ u)

theorem assemble_even {t a s r : ℕ} (h : realizes C (centralizer C {X})
    (paired t s r (Fin a)) (torus t s r (Fin a)))
    (hp : 2*t+a+2*r=p) (hq : 2*t+a+2*s=q) :
    ∃! x : CartanD.Shape p q, TypeD (centralizer C {X}) C x := by
  let x : CartanD.Shape p q := ⟨t,a,s,r,hp,hq⟩
  have hx : TypeD (centralizer C {X}) C x := h
  exact ⟨x,hx,fun y hy ↦ (EvenCartan.distinct y x).mp (compare hy hx)⟩

end

include he hd hs in
theorem Element.even (R : Element C) (hp : Even (p+q)) :
    ∃! x : CartanD.Shape p q, TypeD (centralizer C {R.op}) C x := by
  let _ : LinearOrder R.Weight := LinearOrder.lift' _ (Fintype.equivFin R.Weight).injective
  let D := R.data he hd
  let P := parts D
  have hc : Even (finrank ℂ V) := by rw [← C.gradingSignature_sum,hs]; exact hp
  have ha : ∀ i, D.partner i ≠ i := R.paired hc
  have hsig : D.space.gradingSignature = (p,q) := (R.signature he hd).symm.trans hs
  obtain ⟨hp,hq⟩ := Prod.mk.inj ((P.standard_even ha).2.symm.trans hsig)
  let Q := (R.initial he hd).change (P.normalize ha) (P.unitary_even ha)
  exact assemble_even (even_presentation Q) hp hq

include he hd hs in
theorem Element.odd (R : Element C) (hp : _root_.Odd (p+q)) :
    ∃! x : CartanB.Cartan p q, TypeB (centralizer C {R.op}) C x := by
  let _ : LinearOrder R.Weight := LinearOrder.lift' _ (Fintype.equivFin R.Weight).injective
  let D := R.data he hd
  let P := parts D
  have hc : _root_.Odd (finrank ℂ V) := by rw [← C.gradingSignature_sum,hs]; exact hp
  obtain ⟨i,hi,hu⟩ : ∃! i, D.partner i = i := R.residual hc
  have hsig : D.space.gradingSignature = (p,q) := (R.signature he hd).symm.trans hs
  obtain ⟨hp,hq⟩ := Prod.mk.inj ((P.standard_odd hi hu).2.symm.trans hsig)
  obtain ⟨x,ht,ha,h₁,h₂,h₃⟩ := OddCartan.identify P.t P.a P.s P.r (Parts.residual D i) hp hq
  let Q := (R.initial he hd).change (P.normalizeOdd hi hu) (P.unitary_odd hi hu)
  have hx : TypeB (centralizer C {R.op}) C x := by
    rw [TypeB,CartanB.Langlands.standard,OddCartan.diagonal,ht,ha,h₁,h₂,h₃]
    exact odd_presentation Q
  exact ⟨x,hx,fun y hy ↦ (OddCartan.distinct y x).mp (compare hy hx)⟩

variable {U I : Type} [AddCommGroup U] [Module ℝ U] [Fintype I] (F : Family C U I)

include he hd hs in
theorem Family.even (hp : Even (p+q)) :
    ∃! x : CartanD.Shape p q, TypeD (Regular.centralizer C (Set.range F.op)) C x := by
  obtain ⟨R,_,hR⟩ := F.centralizer
  rw [hR]
  exact R.even he hd hs hp

include he hd hs in
theorem Family.odd (hp : _root_.Odd (p+q)) :
    ∃! x : CartanB.Cartan p q, TypeB (Regular.centralizer C (Set.range F.op)) C x := by
  obtain ⟨R,_,hR⟩ := F.centralizer
  rw [hR]
  exact R.odd he hd hs hp

end BMSZ.Counting.RealMatrix.Regular
