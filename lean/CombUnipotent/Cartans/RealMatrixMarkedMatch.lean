import CombUnipotent.Cartans.RealMatrixMarkedStabilizer

/-! # Matching a freely chosen SO representative with a model orbit -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines
open CartanB.Langlands (Axis N)
open CartanD.Langlands
variable {t s r n : ℕ} {A B G : Type}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {H K : Subgroup (V ≃ₗ[ℂ] V)} [DecidableEq A] [Fintype A]

variable {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

variable {ω : Volume C n}

variable [Fintype B] [Fintype G]

open Cartans Symbols Continuation

variable [FiniteDimensional ℂ V] (he : C.ε = 1) (hd : C.d = 1)
  (a : Place C H t s r A) (z : RealOrbits ω e o)

theorem match_exists :
    ∃ u : Wreath.joint B G, u.val • point z.out.out.param =
      point ((orbitEquiv he hd a z).out.out) := by
  let m := orbitEquiv he hd a z
  have hz : point z.out.out.param = classify z.out :=
    congrArg classify (Quotient.out_eq _)
  have hm : point m.out.out = m.out := Quotient.out_eq _
  have h : (Quotient.mk _ (classify z.out) : ParameterOrbits e o) = m := by
    exact congrArg (orbitEquiv he hd a) (Quotient.out_eq z)
  rw [hz,show orbitEquiv he hd a z = m from rfl,hm]
  exact Quotient.eq.mp ((Quotient.out_eq m).trans h.symm)

def matchRows :
    InducingChange (MulEquiv.refl (Wreath.joint B G))
      (onSubgroup (Physical z.out.out.param) (imaginary z.out.out.param))
      (onSubgroup (Physical ((orbitEquiv he hd a z).out.out))
        (imaginary ((orbitEquiv he hd a z).out.out))) :=
  rowChange _ _ _ (match_exists he hd a z).choose_spec

end BMSZ.Counting.RealMatrix.TypeDModel
