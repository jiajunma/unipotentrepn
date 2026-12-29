import CombUnipotent.Howe.WeylTransport

/-!
# The actions with codomain the generated algebra

Restriction lets us use both group actions on each of the
enveloping images, even on the full Schwartz model.
-/

noncomputable section
namespace BMSZ.Howe
open Module Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
open scoped Classical

open BMSZ.AC BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Theory.Annihilator
open BMSZ.Counting.Continuation UniversalEnvelopingAlgebra
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [AddCommGroup X] [Module ℂ X]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} (hd : P.IsHoweDual Q)
  {ρ : (V →ₗ[ℂ] W) →ₗ[ℂ] End ℂ X}
  (h : Quantization.CCR (P.howeSpace Q hd) ρ)

variable [Nontrivial X]

omit [FiniteDimensional ℂ W] [Nontrivial X] in
theorem inside_mem {G : Set (End ℂ (V →ₗ[ℂ] W))} {x : End ℂ X}
    (hx : x ∈ (weyl h).fixedInside G) : x ∈ (weyl h).algebra := by
  obtain ⟨y,_,rfl⟩ := hx
  exact y.prop

def targetIn (h : Quantization.CCR (P.howeSpace Q hd) ρ) :
    UniversalEnvelopingAlgebra ℂ (matrixLie P) →ₐ[ℂ] (weyl h).algebra :=
  (targetWeyl hd h).codRestrict (weyl h).algebra fun u ↦
    inside_mem hd h ((targetWeyl_range hd h) ▸ (AlgHom.mem_range_self (targetWeyl hd h) u))

def sourceIn (h : Quantization.CCR (P.howeSpace Q hd) ρ) :
    UniversalEnvelopingAlgebra ℂ (matrixLie Q) →ₐ[ℂ] (weyl h).algebra :=
  (sourceWeyl hd h).codRestrict (weyl h).algebra fun u ↦
    inside_mem hd h ((sourceWeyl_range hd h) ▸ (AlgHom.mem_range_self (sourceWeyl hd h) u))

theorem targetIn_gen (u : matrixLie P) :
    targetIn hd h (ι ℂ u) = operatorIn h (Fock.lie u.val 0) :=
  Subtype.ext (targetWeyl_gen hd h u)

theorem sourceIn_gen (u : matrixLie Q) :
    sourceIn hd h (ι ℂ u) = operatorIn h (Fock.lie 0 u.val) :=
  Subtype.ext (sourceWeyl_gen hd h u)

end BMSZ.Howe
