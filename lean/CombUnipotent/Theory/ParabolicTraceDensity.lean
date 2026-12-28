import CombUnipotent.Theory.ParabolicTraceLevi

/-! # Canonical half-density transport along the Levi map -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  [TopologicalSpace M]
  [TopologicalSpace G]
  [MeasurableSpace G]
  {p : Parabolic M G}

open InducedUnitary
namespace Factors
variable (d : Factors p)
variable [IsTopologicalGroup M] [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
variable (X : Action M)

def rho : d.P →* (X.V →L[ℂ] X.V) where
  toFun a := (Real.sqrt (p.modulus (d.levi a)) : ℂ) • operators X (d.levi a)
  map_one' := by simp
  map_mul' a b := by
    simp only [map_mul,Real.sqrt_mul (p.positive (d.levi a)).le,Complex.ofReal_mul,
      smul_mul_assoc,mul_smul_comm,mul_smul]
    exact smul_comm _ _ _

theorem rho_apply (a : d.P) (x : X.V) :
    d.rho X a x = (Real.sqrt (p.modulus (d.levi a)) : ℂ) • X.act (d.levi a) x := rfl

theorem rho_strong (h : ∀ x, Continuous fun m ↦ X.act m x) (x : X.V) :
    Continuous (fun a ↦ d.rho X a x) :=
  (Complex.continuous_ofReal.comp (d.modular.comp d.levi_continuous).sqrt).smul
    ((h x).comp d.levi_continuous)

theorem rho_pair (m : M) (n : p.N) (x : X.V) :
    d.rho X (d.pair (m,n)) x = (Real.sqrt (p.modulus m) : ℂ) • X.act m x := by
  rw [d.rho_apply,d.project]

end Factors

end BMSZ.Theory.CharacterSpace.Parabolic
