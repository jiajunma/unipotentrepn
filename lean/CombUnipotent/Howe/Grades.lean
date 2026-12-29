import CombUnipotent.Howe.Intertwiner
import CombUnipotent.Howe.Native
import CombUnipotent.Theory.GoodIntegralOscillatorLadderCompact
import CombUnipotent.Theory.GoodIntegralOscillatorLadderDense
import CombUnipotent.Analysis.OpenCellCompactTenInstances

/-!
# Compact generation on the actual creation grades

Both actions on the Schwartz space come from the normalized model of
JAMS Lemma 6.2. The two compact groups preserve every grade, including
the vacuum character on the covers. All intertwiners in the criterion
have a finite dimensional domain and land in a single finite grade.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory.InducedUnitary Theory.GoodIntegral.OscillatorChoice.Rallis.Ladder
open Theory.GoodCoinvariant Symplectic BMSZ.Howe

attribute [local instance] dk_compact dk_count dk_open dk_left dk_finite dk_right Two.model_poly

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

def sourceOperators : A.G →* (Model P.dim →L[ℂ] Model P.dim) := rightAction P.ω

def targetOperators : S.G →* (Model P.dim →L[ℂ] Model P.dim) :=
  (operators P.howePair.W).comp (MonoidHom.inl _ _)

def compactSource := P.sourceOperators.comp A.native.K.subtype
def compactTarget := P.targetOperators.comp S.native.K.subtype

theorem sourceStrong (w) : Continuous fun k ↦ P.compactSource k w :=
  (P.ω.strong w).comp (continuous_const.prodMk continuous_subtypeVal)

theorem targetStrong (w) : Continuous fun k ↦ P.compactTarget k w :=
  (P.ω.strong w).comp (continuous_subtypeVal.prodMk continuous_const)

theorem gradeSource (n : ℕ) : InvariantUnder P.compactSource (grade P.dim n) :=
  fun k _ hu ↦ unitary_mem (Two.Fock.unitary P.model
    (h := 1) (g := k.val) (S.native.K.one_mem) k.prop) hu

theorem gradeTarget (n : ℕ) : InvariantUnder P.compactTarget (grade P.dim n) :=
  fun k _ hu ↦ unitary_mem (Two.Fock.unitary P.model
    (h := k.val) (g := 1) k.prop A.native.K.one_mem) hu

/-- The lower part contains translates by the whole pair. -/
def earlier (d : ℕ) : Submodule ℂ (Model P.dim) :=
  P.howePair.lower (grade P.dim) d

/-- The closed cyclic space for the target in the quotient by lower terms. -/
def byTarget (d : ℕ) (v : Model P.dim) :=
  (P.earlier d ⊔ orbit P.targetOperators v).topologicalClosure

def bySource (d : ℕ) (v : Model P.dim) :=
  (P.earlier d ⊔ orbit P.sourceOperators v).topologicalClosure

/-- It suffices to test maps out of the joint lowest space in each degree. -/
structure Harmonics where
  space : ℕ → Submodule ℂ (Model P.dim)
  inside : ∀ d, space d ≤ grade P.dim d
  src : ∀ d, InvariantUnder P.compactSource (space d)
  tgt : ∀ d, InvariantUnder P.compactTarget (space d)
  span : ∀ d, grade P.dim d ≤ (P.earlier d ⊔ space d).topologicalClosure
  first : ∀ d (v : space d) n, (src d).Generates v (grade P.dim n) (P.byTarget d v)
  last : ∀ d (v : space d) n, (tgt d).Generates v (grade P.dim n) (P.bySource d v)

namespace Harmonics
variable {P} (H : P.Harmonics)

theorem column (d : ℕ) (v : H.space d) :
    ∃ C : P.howePair.Column (P.earlier d), P.CompactColumn C ∧ C.v = v.val := by
  have := Submodule.finiteDimensional_of_le (H.inside d)
  obtain ⟨p, κ, hp, ht, hc, hf, he⟩ := compact_column A.dk P.sourceStrong (H.src d) v
    (grade P.dim) (fun _ ↦ inferInstance) P.gradeSource (dense P.dim)
    (Submodule.isClosed_topologicalClosure _) (H.first d v)
  obtain ⟨q, κ', hq, hs, hc', _, he'⟩ := compact_column S.dk P.targetStrong (H.tgt d) v
    (grade P.dim) (fun _ ↦ inferInstance) P.gradeTarget (dense P.dim)
    (Submodule.isClosed_topologicalClosure _) (H.last d v)
  exact ⟨⟨v.val, p.toLinearMap, q.toLinearMap, hp, hq, ht, hs⟩,
    ⟨⟨κ, hc, hf, he⟩, ⟨κ', hc', he'⟩⟩, rfl⟩

def layers : P.CompactLayers where
  piece := grade P.dim
  total := dense P.dim
  columns d := (H.span d).trans <| Submodule.topologicalClosure_mono <|
    sup_le_sup_left (fun v hv ↦ Submodule.subset_span (H.column d ⟨v, hv⟩)) _

end Harmonics
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
