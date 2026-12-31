import CombUnipotent.Theory.BadPacket
import CombUnipotent.Theory.Orthogonal

/-! # Connect the explicit split Cartan proof to (9.1), (9.5) and Theorem 2.20 -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

variable {D : LocalData} [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)]
    {s : Kind} {xs : DualPart} {h : DualOrbit xs (root s)}
    {L : A.Linear} {B R S : Type}
    {z : Signs} {i : Branch} {small : L.model.U → B}
    {join : B × R → S} {lower : L.model.U × R → S}
open Counting.Continuation

omit hATranslation hAFiltration hAFamilies hACartans hVogan in
theorem Connected.prop_9_1 (h : DualOrbit xs (root s))
    (hb : Connected D B (BadFactor.rows xs s) (BadFactor.kind s) (BadFactor.sign xs s) .I)
    (hr : Connected D R (good xs s) s (reduced xs s z) .I)
    (hc : Connected D S xs s z i) (hf : Relevant xs s z i) (w : OnPackets join) :
    Function.Bijective join := by
  have := hc.finite
  have := hr.finite
  have := hb.finite
  apply Counting.prop_9_1 h hf join w.injective (hb.count.trans (BadFactor.count h)) _
    (hc.count.trans (Counting.count_spec h z i))
  have ho : OrbitInput (good xs s) (root s) := h.good
  rw [hr.count,Counting.count_eq hr.valid.1,good_only ho]
  exact (card_family ho _).symm

namespace BadModel
variable (m : BadModel D h L)

/-- This gives the connected diagram used in both orthogonal extension
arguments. No injectivity of any map of paintings occurs as a premise. -/
def diagram (hf : m.Factor small) (w : OnPackets join)
    (sq : ∀ x y, lower (x,y) = join (small x,y)) : Diagram h lower where
  B := B
  gl := m.gl
  small := small
  first := m.first hf
  join := join
  wall := w
  commutes := sq

/-- The three bijections, also for an empty good part or the empty
bad partition. The maps are the normalized induction maps on classes
when the packet and square identifications of §9 are supplied. -/
theorem reduction (hf : m.Factor small) (w : OnPackets join)
    (sq : ∀ x y, lower (x,y) = join (small x,y))
    (hb : Connected D B (BadFactor.rows xs s) (BadFactor.kind s) (BadFactor.sign xs s) .I)
    (hr : Connected D R (good xs s) s (reduced xs s z) .I)
    (hc : Connected D S xs s z i) (hz : Relevant xs s z i) :
    Function.Bijective small ∧ Function.Bijective join ∧ Function.Bijective lower := by
  have hb' := m.bijective hf hb
  have hw := Connected.prop_9_1 h hb hr hc hz w
  refine ⟨hb',hw,?_⟩
  have he : lower = join ∘ Prod.map small id := by
    funext p
    exact sq _ _
  rw [he]
  exact hw.comp (hb'.prodMap Function.bijective_id)

end BadModel

end BMSZ.Theory
