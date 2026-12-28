import CombUnipotent.Theory.WavefrontReadPoint
import CombUnipotent.Theory.WavefrontQuadratic

/-! # Comparison of the registered geometric inputs on isomorphic symbol modules -/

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
  {E H : Type} [AddCommGroup E] [Module (Poly V) E]
  [AddCommGroup H] [Module (Poly V) H] (e : E ≃ₗ[Poly V] H)

include e in
theorem bounded_transfer (b : bounded O E) : bounded O H :=
  fun _ hz ↦ b (Module.support_subset_of_surjective e.toLinearMap e.surjective hz)

variable [Module ℂ E] [IsScalarTower ℂ (Poly V) E] [IsNoetherian (Poly V) E]
  [Module ℂ H] [IsScalarTower ℂ (Poly V) H] [IsNoetherian (Poly V) H]
  (m : OrbitCycle C xs)

include e in
/-- The local comparison is transported only on the bounded locus.
No assertion about the wavefront coefficient outside it is needed. -/
theorem point_transfer (hm : (RealClasses.encode m).support ⊆ O.points)
    (sv : (point O hs h E m).SchmidVilonen hs) :
    (point O hs h H m).SchmidVilonen hs := by
  intro x bx
  have b := bounded_transfer O e.symm (show bounded O H from bx)
  have hr := Weak.reads_of_support O hm b (open_coefficients O hs h E m b sv)
  exact point_of_reads O hs h H m (OrbitRanks.reads_transport e hr) x bx

end WavefrontRow
end BMSZ.Theory
