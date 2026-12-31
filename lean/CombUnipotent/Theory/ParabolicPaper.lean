import CombUnipotent.Theory.ParabolicBlocks
import CombUnipotent.Theory.PaperTheorem
import CombUnipotent.Theory.ParabolicConclusion

/-! # The two JAMS conclusions from full sections, ordinary blocks and restriction summands -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen TypeAPacket
open UnitaryLift
namespace Langlands.BlockData
variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {xs : DualPart} {s : Kind}
    {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {h : DualOrbit xs (root s)}

namespace Models
variable {b : ParabolicFamily D C h z L} (m : Models b.ambient)

omit hRegularCharacters hFamilyOrder hGeometricCut hLinearModels hCharacterAction hPrimitive in
include m in
theorem comparison (d : b.Registered) : CharacterAgreement b.ambient :=
  m.cases.agreement (b.tested d)

theorem theorem_2_3 (g : ConstructionModel D C) (d : b.Registered) :
    ∃ f, ((m.comparison d).model g (b.tested d)).Conclusion f ∧
      ∀ a, C.ac xs s z (b.ind a) = C.ac xs s z (f a).val :=
  b.theorem_2_3 g d (m.comparison d)

end Models

namespace Family
variable {S : Stage} {w : Position C S s z} {ht : DualOrbit S.rows (root s)}
    {F : Central.Parameters D S} {H : Type} [Group H] {B : F.F.Action H}
    {K : TwoSidedIdeal S.R} {cw : Set (Action (T.G s z))}
    (a : Family D C ht z) (chart : F.Chart B w) (adj : F.Action)
    (r : w.Differentiated) (g : ConstructionModel D C)
    (hk : Maximal (B.Admissible F.χ) K) (reps : Paper.Atlas T s z cw)

include a chart adj r g hk reps
omit hRegularCharacters hFamilyOrder hGeometricCut hLinearModels in
theorem row : Paper.Row D (Paper.Special w cw K) (Construction.count S.rows s z) :=
  .other chart adj r g a.input hk reps

theorem classification : Finite (Paper.Classes (Paper.Special w cw K)) ∧
    Nat.card (Paper.Classes (Paper.Special w cw K)) = Construction.count S.rows s z ∧
    ∀ X, Paper.Special w cw K X → Unitarizable X :=
  (a.row chart adj r g hk reps).count_and_form

theorem theorem_2_1 {X : Action (T.G s z)} (mem : Paper.Special w cw K X) :
    ∃ Q : Hermitian X.V, Continuous (fun u : X.V × X.V ↦ Q.B u.1 u.2) ∧
      Q.Definite 1 ⊤ ∧ ∀ (l : T.G s z) x y, Q.B (X.act l x) (X.act l y) = Q.B x y :=
  Paper.theorem_2_1 (a.row chart adj r g hk reps) mem

end Family
end Langlands.BlockData

end BMSZ.Theory
