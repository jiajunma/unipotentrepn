import CombUnipotent.Theory.WavefrontEvery
import CombUnipotent.Analysis.IntegralTenNonzero

/-! # The open support and the actual comparison theorem on any filtration -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {C : ClassicalSpace W} {s : Kind} {xs ys : DualPart}
  (O : OrbitRanks V ys) (hs : RowType C s 0)
  (h : ∀ j, j ∈ O.points ↔ j ∈ SignedAt s xs C.gradingSignature)
  (E : Type) [AddCommGroup E] [Module (Poly V) E] [Module ℂ E]
  [IsScalarTower ℂ (Poly V) E] {v : SYD.Cycle} (r : O.reads E v)

include r

theorem read_bounded : bounded O E := by
  obtain ⟨n,hn,_⟩ := r
  intro z hz
  rw [PrimeSpectrum.mem_zeroLocus]
  intro p hp
  exact z.isPrime.mem_of_pow_mem n
    (((Cycle.power_iff.mp hn).trans (Module.annihilator_le_of_mem_support hz))
      (Ideal.pow_mem_pow hp n))

theorem read_coefficient {j} (hj : j ∈ O.points) : v j = Weak.multiplicity O E j := by
  obtain ⟨n,hn,_,rfl⟩ := r
  rw [Weak.truncate O hn hj,OrbitRanks.weak,sum_apply,Finset.sum_eq_single_of_mem j hj]
  · simp
  · intro i _ hi
    simp [hi.symm]

theorem open_support [Module.Finite (Poly V) E] {j} (hj : j ∈ O.points) :
    Moment.point (O.matrix j) ∈ Module.support (Poly V) E ↔ 0 < v j := by
  refine ⟨O.positive r hj,fun hpos ↦ ?_⟩
  by_contra hm
  rw [read_coefficient O E r hj] at hpos
  obtain ⟨n,hn,_⟩ := r
  rw [Weak.truncate O hn hj] at hpos
  simp [layer_rank_zero E (O.vanish j hj) hm] at hpos

omit r in
/-- The single-point comparison is a consequence of the open readings.
There is no comparison axiom for the new filtration. -/
theorem point_of_reads [IsNoetherian (Poly V) E] (m : OrbitCycle C xs)
    (hr : O.reads E (RealClasses.encode m)) :
    (point O hs h E m).SchmidVilonen hs := by
  intro x _
  refine (cycles_iff hs m ((layers O hs h E).weak (classes O hs h E))).mp ?_
  ext i
  rw [← diagrams_at hs (cycles hs xs m),diagrams_cycles hs,
    ← diagrams_at hs ((layers O hs h E).weak _)]
  have hi := (h _).mpr (BMSZ.Moment.Signed.fixed hs xs i).prop
  exact (read_coefficient O E hr hi).trans
    (coefficient O hs h E _ hi (read_bounded O E hr)).symm

end WavefrontRow
end BMSZ.Theory
