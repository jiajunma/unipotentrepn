import CombUnipotent.Theory.InductionAgreement
import CombUnipotent.Theory.MainTheorem

/-! # The ambient table entry and the cycle of the induced action -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS FinalTwist MeasureTheory
open Analysis.StarExact Analysis.QuotientDual Topology

variable {D : LocalData} [hUnitaryFair : Fact (LocalData.UnitaryFairOn D)]
  [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)]
  [hTopCells : Fact (LocalData.TopCellsOn D)] [hLands : Fact (LocalData.LandsOn D)]
  [hBarbasch : Fact (LocalData.BarbaschOn D)] {xs : DualPart} {s : Kind}
  {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}

/-- Inputs for a table entry. In mixed parity there are no
composition factors and no restriction square to specify. -/
structure AmbientInput (D : LocalData) [Fact (LocalData.CliffordOn D)] (C : Charts T)
    (h : DualOrbit xs (root s)) (z : Signs) : Prop where
  outside : ¬Fits xs s z → Whole D (C.Unip xs s z) xs s z
  pure : Fits xs s z → OrbitInput xs (root s) → Full D (C.Unip xs s z) xs s z
  mixed : Fits xs s z → ¬OrbitInput xs (root s) →
    ∃ (L : A.Linear) (b : AmbientInduction D C h z L), b.Tested ∧ CharacterAgreement b

namespace AmbientInput
variable (g : ConstructionModel D C) (m : AmbientInput D C h z)
include g m

omit hUnitaryFair hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hTopCells
  hLands hBarbasch in
theorem packet : PacketInput D C h z := by
  refine ⟨m.outside,m.pure,?_⟩
  intro hf hn
  obtain ⟨L,b,e,k⟩ := m.mixed hf hn
  exact ⟨L,⟨k.model g e⟩⟩

omit hUnitaryFair hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hTopCells
  hLands hBarbasch in
theorem table : Table21 D (.other C xs s z) (Construction.count? xs s z) :=
  .other g (m.packet g)

omit hUnitaryFair hTopCells hLands hBarbasch in
theorem classification :
    Nonempty (Induced h z ≃ C.Unip xs s z) ∧
    Construction.count? xs s z = some (Nat.card (C.Unip xs s z)) ∧ C.Unitarity xs s z :=
  g.classification (m.packet g)

/-- A proof using the stated target of Theorem 2.1 on this entry. -/
theorem form (a : C.Unip xs s z) :
    ∃ Q : Hermitian (T.rep s z a.val).V,
      Continuous (fun u : (T.rep s z a.val).V × (T.rep s z a.val).V ↦ Q.B u.1 u.2) ∧
      Q.Definite 1 ⊤ ∧ ∀ (k : T.G s z) x y,
        Q.B ((T.rep s z a.val).act k x) ((T.rep s z a.val).act k y) = Q.B x y :=
  theorem_2_1 (m.table g) a

end AmbientInput

namespace CharacterAgreement
variable {b : AmbientInduction D C h z L} (g : ConstructionModel D C) (k : CharacterAgreement b)
  (e : b.Tested)

omit hUnitaryFair hLinearModels hTopCells hLands hBarbasch in
include g k e in
/-- The same bijection computes the actual cycle, not only
the cardinality of the orbit packet. -/
theorem induced_cycle (hf : Fits xs s z) :
    ∃ f : L.model.U × C.Residual xs s z → C.Unip xs s z, Function.Bijective f ∧
      ∀ a, C.ac xs s z (b.ind a) = C.ac xs s z (f a).val ∧
        Nonempty (Action.Match (T.rep s z (f a).val) (T.rep s z (b.ind a))) := by
  obtain ⟨f,hw,hf,_⟩ := (k.reduce g e).induction hf (g.realized h.good (reduced xs s z))
  refine ⟨f,hf,?_⟩
  intro a
  constructor
  · rw [b.cycle e,hw,PacketWeight.atom,Finsupp.sum_single_index (by simp),one_smul]
  · apply (b.series e a).simple_subobject
    rw [hw]
    simp [PacketWeight.atom]

end CharacterAgreement

end BMSZ.Theory
