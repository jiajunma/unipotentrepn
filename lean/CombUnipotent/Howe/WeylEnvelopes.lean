import CombUnipotent.Howe.WeylPolarizations
import CombUnipotent.AC.TwistDegree
import CombUnipotent.Analysis.IntegralFockDualAxis

/-!
# The two enveloping homomorphisms of the oscillator

Use the complex skew matrices in the PBW comparison. On the
Schrödinger space the target acts on the domain of the rectangular
matrix and the source on its codomain.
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

def targetMoment (h : Quantization.CCR (P.howeSpace Q hd) ρ) :
    matrixLie P →ₗ⁅ℂ⁆ End ℂ X where
  toLinearMap := (Quantization.quadratic (P.howeSpace Q hd) ρ).comp
    ((Schrodinger.pushTarget W).comp P.g.subtype)
  map_lie' {u v} := by
    have e : Fock.lie (u.val * v.val - v.val * u.val) (0 : End ℂ W) =
        Fock.lie u.val 0 * Fock.lie v.val 0 - Fock.lie v.val 0 * Fock.lie u.val 0 := by
      ext f x
      simp [Fock.lie_apply]
    change Quantization.quantize _ ρ (Schrodinger.pushTarget W (u.val * v.val - v.val * u.val)) =
      ⁅Quantization.quantize _ ρ (Schrodinger.pushTarget W u.val),
        Quantization.quantize _ ρ (Schrodinger.pushTarget W v.val)⁆
    simp only [Schrodinger.pushTarget_eq,e]
    exact h.bracket rfl (lie_mem hd u.prop Q.g.zero_mem) _

def sourceMoment (h : Quantization.CCR (P.howeSpace Q hd) ρ) :
    matrixLie Q →ₗ⁅ℂ⁆ End ℂ X where
  toLinearMap := (Quantization.quadratic (P.howeSpace Q hd) ρ).comp
    ((Schrodinger.pushSource V).comp Q.g.subtype)
  map_lie' {u v} := by
    have e : Fock.lie (0 : End ℂ V) (u.val * v.val - v.val * u.val) =
        Fock.lie 0 u.val * Fock.lie 0 v.val - Fock.lie 0 v.val * Fock.lie 0 u.val := by
      ext f x
      simp [Fock.lie_apply]
    change Quantization.quantize _ ρ (Schrodinger.pushSource V (u.val * v.val - v.val * u.val)) =
      ⁅Quantization.quantize _ ρ (Schrodinger.pushSource V u.val),
        Quantization.quantize _ ρ (Schrodinger.pushSource V v.val)⁆
    simp only [Schrodinger.pushSource_eq,e]
    exact h.bracket rfl (lie_mem hd P.g.zero_mem u.prop) _

def targetWeyl (h : Quantization.CCR (P.howeSpace Q hd) ρ) :
    UniversalEnvelopingAlgebra ℂ (matrixLie P) →ₐ[ℂ] End ℂ X :=
  lift ℂ (targetMoment hd h)

def sourceWeyl (h : Quantization.CCR (P.howeSpace Q hd) ρ) :
    UniversalEnvelopingAlgebra ℂ (matrixLie Q) →ₐ[ℂ] End ℂ X :=
  lift ℂ (sourceMoment hd h)

theorem targetWeyl_gen (u : matrixLie P) :
    targetWeyl hd h (ι ℂ u) = Quantization.quantize (P.howeSpace Q hd) ρ (Fock.lie u.val 0) := by
  rw [targetWeyl,lift_ι_apply,← Schrodinger.pushTarget_eq]
  rfl

theorem sourceWeyl_gen (u : matrixLie Q) :
    sourceWeyl hd h (ι ℂ u) = Quantization.quantize (P.howeSpace Q hd) ρ (Fock.lie 0 u.val) := by
  rw [sourceWeyl,lift_ι_apply,← Schrodinger.pushSource_eq]
  rfl

end BMSZ.Howe
