import CombUnipotent.Theory.DistributionTwist
import CombUnipotent.Theory.PaperRepresentatives

/-! # Identify the full packet coordinates before determinant twisting -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open GoodTower (twist)
open UnitaryLift (ShortExact)
open CharacterSpace

namespace Langlands
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {G : Type} [Group G] {I : Type}

namespace FullTrace
variable (t : FullTrace T s z) (atlas : Paper.Atlas T s z t.X.cw)

def packet (atlas : Paper.Atlas T s z t.X.cw) (C : Charts T) (xs : DualPart) :
    t.X.Block (C.Unip xs s z) where
  π a := T.rep s z a.val
  member a := t.member _ a.property.irr.1
  simple a := a.property.irr.2
  separate a b e he :=
    Subtype.ext (atlas.separate _ _ a.property.irr b.property.irr
      ⟨GoodTower.matchOfEquiv e he⟩)

variable (hx : t.X ∈ D.characters (T.G s z))

def χ (hx : t.X ∈ D.characters (T.G s z)) (atlas : Paper.Atlas T s z t.X.cw)
    (C : Charts T) (xs : DualPart) : CharacterCoordinates T s z (C.Unip xs s z) :=
  t.read.coordinates (t.packet atlas C xs) hx

theorem on_basis (a i : C.Unip xs s z) :
    (t.χ hx atlas C xs).read (T.rep s z a.val) i = if a = i then 1 else 0 := by
  let b := t.packet atlas C xs
  have h : t.read.trace (T.rep s z a.val) = b.expand (Finsupp.single a 1) := by
    rw [b.single,one_smul]
    rfl
  rw [χ,t.read.coefficient b hx h,Finsupp.single_apply]
  simp only [eq_comm (a := i)]

omit hCharacterIndependent in
theorem twisted_read (δ : T.G s z →* ℂ) (hc : ∀ Y ∈ t.X.cw, twist δ Y ∈ t.X.cw)
    {a b : T.A} (ha : a ∈ T.cw s z) (hb : b ∈ T.cw s z)
    (m : Action.Match (twist δ (T.rep s z a)) (T.rep s z b)) (i : C.Unip xs s z) :
    (t.twistCoordinates (t.packet atlas C xs) hx δ hc).read (T.rep s z a) i =
      (t.χ hx atlas C xs).read (T.rep s z b) i := by
  have h := trace_match hx t.closed (hc _ (t.member _ ha)) (t.member _ hb) m
  exact DFunLike.congr_fun (congrArg (t.packet atlas C xs).expand.leftInverse h) i

end FullTrace
end Langlands

end BMSZ.Theory
