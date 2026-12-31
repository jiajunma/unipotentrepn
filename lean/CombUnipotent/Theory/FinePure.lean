import CombUnipotent.Theory.FinePureChart

/-! # Pure real induction directly from the common geometric stages -/

noncomputable section

namespace BMSZ.Theory.FinePure
open BMSZ.Orbit
open GoodUnitary (Slots)
open FineMatrix (Model Frame)
open Counting Counting.BlockSigns
open scoped Classical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {xs : DualPart} {s : Analysis.Kind} {h : DualOrbit xs (root s)}

open Analysis (Kind)
open Construction Analysis.SectionTen.InductionStep
open Counting.Continuation Langlands CharacterSpace
variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] {P : WallProduct} {q : Standards P}
    {M J : Type} [Group M] {r : SmallStandards D q J M G}
variable {T : Tower} {C : Charts T} {L : A.Linear} {b : BadModel D h L}

/-- Pure real input before restricting to the special group. The
Cartan parameter, the principal model and the actual induced action
use one and the same painting. -/
structure Data (C : Charts T) (b : BadModel D h L) (r : SmallStandards D q J M G) where
  tag : L.model.U ↪ J
  ind : L.model.U → Action G
  ordinary : ∀ x, (r.linear.π (tag x),ind x) ∈ r.p.models
  packet : Set P.U
  connected : Connected D packet (BadGroup.rows xs s) (BadGroup.kind s)
    (BadGroup.sign xs s) .I
  family : ParabolicFamily D C (BadGroup.orbit h) (BadGroup.sign xs s) L
  registered : family.Registered
  unit : C.Residual (BadGroup.rows xs s) (BadGroup.kind s) (BadGroup.sign xs s)
  setup : Setup r.p.target xs s
  chart : r.bad.Chart
  split : ∀ a, Split setup chart h (Equiv.cast b.source a) (ind (L.parameter a))
  cartan : SplitX s (nb xs s)
  splitCartan : cartan ∈ D.splitCartans _ _
  view : P.U → cartan.target
  vogan : ∀ a, (split a).series.Vogan cartan view

namespace Data
variable (d : Data C b r)

def sections : PureSections C b r where
  tag := d.tag
  ind := d.ind
  ordinary := d.ordinary
  packet := d.packet
  connected := d.connected
  family := d.family
  registered := d.registered
  unit := d.unit
  compact := d.setup.family
  pictures x := by
    obtain ⟨a,rfl⟩ := (A.Linear.thm_2_12 b.member).2 x
    exact (d.split a).picture
  stages := Or.inr ⟨d.cartan,d.splitCartan,d.view,fun a ↦ ⟨(d.split a).series,d.vogan a⟩⟩

end Data

end BMSZ.Theory.FinePure
