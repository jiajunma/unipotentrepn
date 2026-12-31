import CombUnipotent.Theory.DistributionIsomorphism
import CombUnipotent.Theory.GoodTowerTwist

/-! # Character coordinates for a twist along a smooth composition series -/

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
variable {D : LocalData}
    [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {G : Type} [Group G] {I : Type}

def twistExact (δ : G →* ℂ) {U V W : Action G} (m : ShortExact U V W) :
    ShortExact (twist δ U) (twist δ V) (twist δ W) where
  i := m.i
  q := m.q
  inc g v := by
    change U.V at v
    change m.i (δ g • U.act g v) = δ g • V.act g (m.i v)
    rw [map_smul,m.inc]
  proj g v := by
    change V.V at v
    change m.q (δ g • V.act g v) = δ g • W.act g (m.q v)
    rw [map_smul,m.proj]
  closed := m.closed
  openMap := m.openMap
  onto := m.onto
  exactness := m.exactness

/-- The ordinary smooth category on the ambient group. -/
structure FullTrace (T : Tower) (s : Kind) (z : Signs) where
  X : CharacterSpace (T.G s z)
  member : ∀ a ∈ T.cw s z, T.rep s z a ∈ X.cw
  closed : ∀ {U V W : Action (T.G s z)}, ShortExact U V W → V ∈ X.cw → U ∈ X.cw

namespace FullTrace
variable (t : FullTrace T s z) (b : t.X.Block I)

def read : Reading T s z t.X where
  subgroup := MonoidHom.id _
  member := t.member
  closed := t.closed
  project := LinearMap.id

def twistCoordinates (hx : t.X ∈ D.characters (T.G s z))
    (δ : T.G s z →* ℂ) (hc : ∀ Y ∈ t.X.cw, twist δ Y ∈ t.X.cw) :
    CharacterCoordinates T s z I where
  dom := t.X.cw
  cw := t.member _
  read Y := b.expand.leftInverse (t.X.trace (twist δ Y))
  zero Y hy h i := by
    rw [(hCharacterAdditive.out _ hx).1 _ (hc Y hy) h,map_zero]
    rfl
  add {U V a} ha m hv := by
    have hu := t.closed m hv
    have h := (hCharacterAdditive.out _ hx).2 _ (hc _ hu) _ (hc _ hv)
      _ (hc _ (t.member a ha.1)) (twistExact δ m)
    exact ⟨hu,fun i ↦ by rw [h,map_add,add_apply]⟩

end FullTrace
end Langlands

end BMSZ.Theory
