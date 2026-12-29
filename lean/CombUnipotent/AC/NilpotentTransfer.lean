import CombUnipotent.AC.NilpotentIdeal
import CombUnipotent.Howe.FullAscending
import CombUnipotent.Howe.TraceNilpotent

/-! # Transferring nilpotent support without a regular descent assumption -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem switch_nilpotent (f : W →ₗ[ℂ] V) (g : V →ₗ[ℂ] W)
    (h : IsNilpotent (f.comp g)) : IsNilpotent (g.comp f) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1,by rw [Howe.Scale.power_cross,hn,LinearMap.zero_comp,LinearMap.comp_zero]⟩

namespace Model

include Z in
theorem transport_nil : ∃ l, Transport (Pol ι) (nilIdeal Q) (nilIdeal P) l := by
  apply Transport.of_radical _ (Ideal.fg_of_isNoetherianRing _)
  rw [Z.src,Z.tgt,← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
    Ideal.map_le_iff_le_comap]
  intro p hp
  apply Ideal.mem_comap.mpr
  apply MvPolynomial.mem_vanishingIdeal_iff.mpr
  intro z hz
  rw [pullback_eval,Z.chart.adj]
  have hz' : β z ∈ P.polarization Q := by rw [← Z.onto]; exact ⟨z,rfl⟩
  apply hp _ (P.momentLeft_mem_p Q Z.chart.dual _ hz')
  apply switch_nilpotent
  apply nilIdeal_zero (Q := Q)
  intro r hr
  have e := MvPolynomial.mem_zeroLocus_iff.mp hz _ (Ideal.mem_map_of_mem _ hr)
  rw [pullback_eval,Z.chart.adj] at e
  exact e

end Model
end BMSZ.AC
