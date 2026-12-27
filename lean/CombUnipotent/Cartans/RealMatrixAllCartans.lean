import CombUnipotent.Cartans.RealMatrixCartanAlgebra

/-! # Existence and uniqueness of orthogonal Cartan shapes in a prescribed space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open Change
variable {C : ClassicalSpace V} {H : Subgroup (V ≃ₗ[ℂ] V)}

variable {p q : ℕ} (he : C.ε = 1) (hd : C.d = 1) (hs : C.gradingSignature = (p,q))

theorem TypeD.isCartan {x : CartanD.Shape p q} (h : TypeD H C x) : IsCartan C H :=
  (shapeD x).of_realization (even_rank _ _ _ _).le (maximal_even _ _ _ _) h

theorem TypeB.isCartan {x : CartanB.Cartan p q} (h : TypeB H C x) : IsCartan C H :=
  (shapeB x).of_realization (odd_rank _ _ _ _).le (maximal_odd _ _ _ _ _) h

include he hd hs

theorem IsCartan.even_iff (hp : Even (p+q)) :
    IsCartan C H ↔ ∃! x : CartanD.Shape p q, TypeD H C x := by
  constructor
  · rintro ⟨F,hf,hr⟩
    exact F.even hf hr he hd hs hp
  · rintro ⟨_,hx,_⟩
    exact hx.isCartan

theorem IsCartan.odd_iff (hp : _root_.Odd (p+q)) :
    IsCartan C H ↔ ∃! x : CartanB.Cartan p q, TypeB H C x := by
  constructor
  · rintro ⟨F,hf,hr⟩
    exact F.odd hf hr he hd hs hp
  · rintro ⟨_,hx,_⟩
    exact hx.isCartan

theorem TypeD.exists_in (x : CartanD.Shape p q) :
    ∃ H, IsCartan C H ∧ TypeD H C x :=
  (shapeD x).exists_realization (even_rank _ _ _ _).le (maximal_even _ _ _ _) he hd
    (hs.trans (EvenCartan.signature x).symm)

theorem TypeB.exists_in (hp : _root_.Odd (p+q)) (x : CartanB.Cartan p q) :
    ∃ H, IsCartan C H ∧ TypeB H C x := by
  obtain ⟨n,hn⟩ := hp
  exact (shapeB x).exists_realization (odd_rank _ _ _ _).le (maximal_odd _ _ _ _ _) he hd
    (hs.trans (CartanB.Langlands.standard_signature x hn).symm)

end BMSZ.Counting.RealMatrix.Regular
