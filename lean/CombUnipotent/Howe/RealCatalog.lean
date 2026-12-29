import CombUnipotent.Theory.InductionCartanPull
import CombUnipotent.Howe.ChangeGroups
import CombUnipotent.Howe.RealTransport
import CombUnipotent.Theory.GoodIntegralOscillatorModels
import CombUnipotent.Theory.GoodCoinvariantScoped

/-!
# Real Howe duality in the parameter catalog

The catalog can use arbitrary names for the elements of the two covers.
Its atlas is required to enumerate the actual Casselman–Wallach category.
The oscillator chosen by the catalog may use a different polarization.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice

open Analysis Analysis.SectionTen.InductionStep ClassicalGroup
open DualPart Orbit Counting Counting.BlockSigns Construction
open GoodTower GoodCoinvariant GoodParameter InducedUnitary

variable {D : LocalData} {M : Models} (b : Catalog D M)

/-- Specify the objects of the atlas by the smoothness, growth and
Harish-Chandra length conditions on the real group in its given chart. -/
def SmoothAtlas : Prop :=
  ∀ s z (h : Parameter.Valid s z) (X : Action (M.G s z)),
    X ∈ (M.atlas s z).cw ↔ CasselmanWallach (b s z h).cover
      (operators (Langlands.pull (b s z h).chart.toMonoidHom X))

/-- On valid signatures the two group charts and the oscillator comparison give
the real model. The full atlas comparison is required on the target side. -/
theorem real_model {D : LocalData} {M : GoodCoinvariant.Models} (b : GoodParameter.Catalog D M)
    (a : OscillatorChoice.SmoothAtlas b) (s : Kind) (z w : Signs)
    (hz : Parameter.Valid s z) (hw : Parameter.Valid s.dual w) :
  ((OscillatorChoice.models b).dualPair s z w).RealModel := by
  let f := b s z hz
  let p := b s.dual w hw
  have hd : p.base.sig.kind = f.base.sig.kind.dual := by
    rw [p.kind, f.kind]
  obtain ⟨l, ω, ⟨dual⟩, h⟩ := f.cover.oscillator p.cover (.inl hd)
  let P : SchrödingerPair f.base p.base :=
    ⟨f.cover, p.cover, hd, l, ω, dual, h⟩
  have hW : OscillatorChoice.Realizes f.chart p.chart
      ((OscillatorChoice.models b).W s z w) P.standard := by
    rw [OscillatorChoice.on_pair b hz hw]
    exact OscillatorChoice.realFormAction_realizes f p P.standard
  obtain ⟨e, he⟩ := hW
  exact ⟨f.base, p.base, P, ⟨{
    source := p.chart
    target := f.chart
    e := e
    oscillator := he
    onSource := fun X hX => (a _ _ hw X).mp hX
    onTarget := a _ _ hz
  }⟩⟩

variable (a : SmoothAtlas b)
include a

/-- The comparison uses the prescribed covers on both sides, including
the characters used in normalizing their oscillator. -/
theorem real_howe (s : Kind) (z w : Signs) (hz : Parameter.Valid s z)
    (hw : Parameter.Valid s.dual w) :
    ((models b).dualPair s z w).Howe ∧ ((models b).dualPair s z w).Closed := by
  let f := b s z hz
  let p := b s.dual w hw
  have hd : p.base.sig.kind = f.base.sig.kind.dual := by rw [p.kind,f.kind]
  obtain ⟨l,ω,⟨dual⟩,h⟩ := f.cover.oscillator p.cover (.inl hd)
  let P : SchrödingerPair f.base p.base := ⟨f.cover,p.cover,hd,l,ω,dual,h⟩
  have hW : Realizes f.chart p.chart ((models b).W s z w) P.standard := by
    rw [on_pair b hz hw]
    exact realFormAction_realizes f p P.standard
  obtain ⟨e,he⟩ := hW
  let c : Pair.Coordinates P.howePair ((models b).dualPair s z w) :=
    { source := p.chart
      target := f.chart
      e := e
      oscillator := he
      onSource := fun X hX ↦ (a _ _ hw X).mp hX
      onTarget := a _ _ hz }
  exact ⟨c.howe P.howe,c.closed P.howeClosure⟩

theorem real_stable : (models b).Stable :=
  fun s z w h ↦ (real_howe b a s z w h.1 h.2).2

theorem real_duality : ((models b).tower (real_stable b a)).HoweDuality where
  target {s z w x y v} h g := by
    have q := (real_howe b a s z w h.1.1 h.1.2).1
    obtain ⟨i,hi⟩ := q.target (Models.Registered.related (real_stable b a) h)
      (Models.Registered.related (real_stable b a) g)
    exact (M.atlas s z).separate y h.2.2.1.1 v g.2.2.1.1 ⟨matchOfEquiv i hi⟩
  source {s z w x u y} h g := by
    have q := (real_howe b a s z w h.1.1 h.1.2).1
    obtain ⟨i,hi⟩ := q.source (Models.Registered.related (real_stable b a) h)
      (Models.Registered.related (real_stable b a) g)
    exact (M.atlas s.dual w).separate x h.2.1.1 u g.2.1.1 ⟨matchOfEquiv i hi⟩

theorem real_multiplicity : ((models b).tower (real_stable b a)).HoweMultiplicity := by
  intro s z w x y h hx hy
  have q := Pair.projection (P := (models b).dualPair s z w) (X := M.rep s.dual w x)
    (((models b).tower (real_stable b a)).coinvariants h hx.1)
  exact q.multiplicity (real_howe b a s z w h.1 h.2).1
    ((M.atlas s.dual w).member x hx.1) hx.2 ((M.atlas s z).member y hy.1) hy.2

end BMSZ.Theory.GoodIntegral.OscillatorChoice
