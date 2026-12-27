import CombUnipotent.Theory.FineCWRegular

/-! # From the chosen smooth charts to the compact regularity condition -/

noncomputable section

namespace BMSZ.Theory.FineCW
open BMSZ.Orbit
open FineExterior (Regular)
open Analysis.SectionTen.InductionStep
open scoped Classical

open Analysis (Kind)
open Construction
open GoodTower (Atlas SmoothCategory)
open Orthogonal (SpecialGroup Piece)
variable {S : Stage} {s : Kind} {z : Signs} {T : Tower} {C : Charts T}
    {u : Position C S s z} {a : T.A} {A : Atlas T}
    {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K]
    (f : K →* S.G) (hf : Continuous f)

include hf in
theorem representative (h : u.Regular a) :
    Regular (u.group.toMonoidHom.comp f) (T.rep s z a) :=
  regular (SmoothInduction.regular h) h.poly (fun x ↦ (h.strong x).comp hf)

include hf in
theorem category (c : SmoothCategory A C) (u : Position C S s z)
    (X : Action (T.G s z)) (h : X ∈ (A s z).cw) :
    Regular (u.group.toMonoidHom.comp f) X := by
  obtain ⟨Y,hY,i,e⟩ := c.presentation u X h
  have hi : Topology.IsInducing i.e.symm.toLinearEquiv.toLinearMap :=
    i.e.symm.toHomeomorph.isInducing
  exact regular ⟨hi.firstCountableTopology,GoodTower.transport_complete i.e hY⟩
    hi.polynormableSpace (fun x ↦ (GoodTower.orbit_continuous i e x).comp hf)

include hf in
theorem native (c : SmoothCategory A C) (u : Position C S s z)
    {X : Action (T.G s z)} (h : X ∈ (A s z).cw) :
    Regular f (Langlands.pull u.group.toMonoidHom X) :=
  pull _ (category f hf c u X h)

/-- A summand of the pullback to the determinant kernel is automatically
regular on its own compact subgroup. -/
theorem piece {Y : Action (SpecialGroup S)} (p : Piece u a Y) (h : u.Regular a)
    (g : K →* SpecialGroup S) (hg : Continuous g) : Regular g Y :=
  summand (representative ((SpecialGroup S).subtype.comp g)
    (continuous_subtypeVal.comp hg) h)
    p.embed p.project p.left (fun k ↦ p.embedding (g k))

end BMSZ.Theory.FineCW
