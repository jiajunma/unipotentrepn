import CombUnipotent.Howe.WeylRegular

/-!
# Invariant preimages without increasing PBW degree

Apply algebraic averaging to the adjoint orbit of one given
preimage. Its image and its class modulo each filtration piece
are tested by arbitrary linear functionals.
-/

noncomputable section
namespace BMSZ.Howe
open Module Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
open scoped Classical

open BMSZ.AC BMSZ.AC.Symbols BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Theory.Annihilator
open BMSZ.Counting.Continuation UniversalEnvelopingAlgebra
open ClassicalSpace.PolarOrbit OrbitFibre
attribute [local instance 2000] LieRing.ofAssociativeRing

namespace CenterImage
open AC.Isometry
variable {V : Type} [AddCommGroup V] [Module ℂ V] {P : ClassicalSpace V}

variable [FiniteDimensional ℂ V]

def fullInvariants (P : ClassicalSpace V) : Subalgebra ℂ (algebra P) where
  carrier := {u | ∀ g : P.isometryGroup, twist g u = u}
  zero_mem' _ := map_zero _
  one_mem' _ := map_one _
  add_mem' ha hb g := (map_add _ _ _).trans (congrArg₂ (· + ·) (ha g) (hb g))
  mul_mem' ha hb g := (map_mul _ _ _).trans (congrArg₂ (· * ·) (ha g) (hb g))
  algebraMap_mem' c g := (twist g).commutes c

variable {T : Type} [AddCommGroup T] [Module ℂ T]

theorem invariant_lift (w : algebra P →ₗ[ℂ] T) (u : algebra P)
    (e : ∀ g : P.isometryGroup, w (twist g u) = w u) :
    ∃ v ∈ fullInvariants P, w v = w u ∧
      ∀ n : ℕ, u ∈ (pbw P).V ^ n → v ∈ (pbw P).V ^ n := by
  obtain ⟨v,hv,hi⟩ := (twist_regular u).average
  refine ⟨v,fun g ↦ hi g (twist g).toLinearMap (fun k ↦ (twist_mul g k u).symm),?_,?_⟩
  · apply Fock.dual_ext
    intro φ
    exact hv (φ.comp w) _ (fun g ↦ congrArg φ (e g))
  intro n hn
  let L := (pbw P).V ^ n
  apply (Submodule.Quotient.mk_eq_zero L).mp
  apply Fock.dual_ext
  intro φ
  exact hv (φ.comp L.mkQ) _ fun g ↦
    congrArg φ ((Submodule.Quotient.mk_eq_zero L).mpr (filtered g n hn))

end CenterImage

end BMSZ.Howe
