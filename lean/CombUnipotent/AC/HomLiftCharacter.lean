import CombUnipotent.AC.HomJoint

/-! # Both infinitesimal characters on the actual space of algebraic classes -/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

open Module Howe Howe.JointTest Analysis.SectionTen.Moment Fock IdealTransfer
open Theory Theory.Paper.JAMS.Family Analysis.SectionTen.InductionStep

namespace HomJoint

variable {n N : ℕ} {E X L ι K : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup L] [Module ℂ L]
  {H : ClassicalSpace E} (b : Darboux H (Fin N × Fin n))
  {ρ : E →ₗ[ℂ] End ℂ (Pol ι)} (h : Quantization.CCR H ρ)
  {F : Layers L X} (d : Family.linear.U n →ₐ[ℂ] End ℂ (alg F))
  (θ : Family.linear.U n →ₐ[ℂ] Family.linear.U n)
  (r : K → End ℂ (Pol ι)) (k : K → End ℂ (alg F))

open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature

variable [FiniteDimensional ℂ E]
  (hr : ∀ t i j, Commute (leftMap b h (generator i j)) (r t))

theorem hom_lift {a c : List ℤ} (ha : a.length = n) (hc : c.length = N)
    (he : (c : Multiset ℤ) = UnitaryLift.row (N-n) + (a : Multiset ℤ))
    (hd : Infinitesimal d (Center n).val (linearChar n a)) :
    Infinitesimal (action b h d (AlgHom.id ℂ _) r k hr) (Center N).val (linearChar N c) :=
  hom_infinitesimal b h d _ _ (diagonal b h d (AlgHom.id ℂ _) r k)
    (spans b h d _ r k) (fun i j ↦ action_class b h d _ r k hr (generator i j)) ha hc he hd

theorem ordinary_lift {g : GroupLabel} (u : Fin n ≃ Axis g)
    {a c : List ℤ} (ha : a.length = n) (hc : c.length = N)
    (he : (c : Multiset ℤ) = UnitaryLift.row (N-n) + (a : Multiset ℤ).map Neg.neg)
    (hd : Infinitesimal d (Center n).val (linearChar n a)) :
    Infinitesimal (action b h d (sourceChange u) r k hr) (Center N).val (linearChar N c) :=
  ordinary_infinitesimal b h d _ u _ (diagonal b h d (sourceChange u) r k)
    (spans b h d _ r k) (fun i j ↦ action_class b h d _ r k hr (generator i j)) ha hc he hd

end HomJoint
end BMSZ.AC.TypeA
