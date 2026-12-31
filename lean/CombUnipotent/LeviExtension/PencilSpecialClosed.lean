import CombUnipotent.LeviExtension.PencilSpecialTarget
import CombUnipotent.LeviExtension.PencilSpecialNegative
import CombUnipotent.LeviExtension.PencilRankEntry
import CombUnipotent.LeviExtension.PencilRankRank
import CombUnipotent.Analysis.IntegralMarkOrbitExistence
import CombUnipotent.Orbit.ResidualForm

/-! # Transport the induced cycle to Q’s signature and apply the typed zero lemma -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Analysis
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.Orbit.Isotropic BMSZ.Orbit.Levi
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    (O : OrbitRanks V xs) (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly V) N] [IsScalarTower ℂ (Poly V) N]
    [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {κ : Kind} {v : SYD.Point}
    {T : End ℂ V} {D : ILS} {Y : SYD}
    {k i n : ℕ} {m : SYD.Cycle}
    {E : Submodule ℂ V} (hE : Isotropic Q E)

/-- Transport the induced cycle to Q’s signature and apply the typed zero lemma. -/
theorem pencil_special_closed (hr : Graded.Realizes Q κ) (hp : 0 < k)
    (hk : second xs ≤ k) (hq : quaternionic κ → k % 2 = 0)
    (hd : finrank ℂ E = k)
    (hm : SYD.Over κ xs hE.adapted.space.gradingSignature m)
    (hv : v ∉ (orbitRanks Q (induceComplex κ k xs)).points) :
    inductionMap κ k m v = 0 := by
  have hsig : hE.adapted.space.gradingSignature + eqPair k = Q.gradingSignature := by
    simpa [eqPair, hd] using hE.signature.symm
  have hOver' : SYD.Over κ (induceComplex κ k xs)
      (hE.adapted.space.gradingSignature + eqPair k) (inductionMap κ k m) :=
    SYD.Over.induce hm hp hk hq
  have hOver : SYD.Over κ (induceComplex κ k xs) Q.gradingSignature
      (inductionMap κ k m) := by
    rw [← hsig]
    exact hOver'
  exact pencil_special_negative hr hOver hv

end BMSZ.Theory.LeviExtension.Effective
