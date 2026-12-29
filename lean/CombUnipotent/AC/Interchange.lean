import CombUnipotent.AC.Full
import CombUnipotent.Analysis.IntegralCompactMoves

/-! # Commutation of the vacuum substitutions on a full chart -/

namespace BMSZ.AC.FullChart
open BMSZ Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open scoped Classical
open MvPolynomial

theorem interchange {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {P : ClassicalSpace W} {Q : ClassicalSpace V}
    {ι : Type} {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
    (C : Chart P Q α β) {u : W ≃ₗ[ℂ] W} {v : V ≃ₗ[ℂ] V}
    {q r : Module.End ℂ (ι → ℂ)}
    (hq : ∀ z, β (q z) = howeAction (1,v) (β z))
    (hr : ∀ z, β (r z) = howeAction (u,1) (β z))
    {A B : Pol ι → Pol ι} {c d : ℂ} (ha : Pull A q c) (hb : Pull B r d) (p : Pol ι) :
  B (A p) = A (B p) :=
  by
    apply MvPolynomial.funext
    intro z
    have he : q (r z) = r (q z) := by
      apply C.injective
      rw [hq, hr, hr, hq]
      rfl
    rw [hb, ha, ha, hb, he, mul_left_comm]

end BMSZ.AC.FullChart
