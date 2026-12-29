import CombUnipotent.Howe.Lowest
import CombUnipotent.Howe.Earlier
import CombUnipotent.Analysis.OpenCellCompactTenInstances

/-!
# The lowest space for the two compact covers

Average once over the product. The discarded space is the intersection
of the current grade with the closure of all lower full-group orbits.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory.GoodIntegral.OscillatorChoice.Rallis.Ladder
open BMSZ.Howe Symplectic MeasureTheory

attribute [local instance] dk_compact dk_count Two.model_poly

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

def bothCompact : S.native.K × A.native.K →* (Model P.dim →L[ℂ] Model P.dim) :=
  P.pairOperators.comp (S.native.K.subtype.prodMap A.native.K.subtype)

theorem bothStrong (v) : Continuous fun k ↦ P.bothCompact k v :=
  (P.ω.strong v).comp ((continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd))

theorem gradeBoth (d : ℕ) : InvariantUnder P.bothCompact (grade P.dim d) :=
  fun k _ hx ↦ unitary_mem (Two.Fock.unitary P.model (h := k.1.val) (g := k.2.val)
    k.1.prop k.2.prop) hx

theorem lowest (d : ℕ) :
    ∃ J : Lowest (grade P.dim d) (P.earlier d).topologicalClosure,
      InvariantUnder P.compactSource J.space ∧ InvariantUnder P.compactTarget J.space := by
  have hz : InvariantUnder P.bothCompact (P.earlier d).topologicalClosure :=
    fun k ↦ (P.pair_earlier d).closure (k.1.val, k.2.val)
  obtain ⟨J, h⟩ := compact_lowest (Measure.haar (G := S.native.K × A.native.K))
    P.bothStrong (P.gradeBoth d) hz
  exact ⟨J, fun k ↦ h (1,k), fun k ↦ h (k,1)⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
