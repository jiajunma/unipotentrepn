import CombUnipotent.Theory.InductionCartanPull

/-! # Matching the standard Langlands parameters in Counting Lemma 9.4 -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open InducedUnitary

namespace Langlands

/-- Parameters on a fixed Cartan. The covectors are the values of ξ on
the weight parameters. The Cartan representations need not be lines. -/
structure Family (Λ D H : Type) [Group H] where
  ξ : Λ → D
  Γ : Λ → Action H

variable {G H K : Type} [Group G] [Group H] [Group K]
    {Λ M A B C : Type}

namespace Family

def Same (u v : Family Λ A G) : Prop :=
  (∀ a, u.ξ a = v.ξ a) ∧ ∀ a, Nonempty (Action.Match (u.Γ a) (v.Γ a))

/-- The two tests in §6.5 on a matching Cartan. The map d is the
transpose of the differential of ζ, in the given coordinates. -/
def Restricts (ζ : G × H →* K) (d : C → A × B)
    (t : Family (Λ × M) C K) (x : Family Λ A G) (y : Family M B H) : Prop :=
  (∀ a b, d (t.ξ (a,b)) = (x.ξ a,y.ξ b)) ∧
    ∀ a b, Nonempty (Action.Match (pull ζ (t.Γ (a,b))) (tensor (x.Γ a) (y.Γ b)))

theorem compare {ζ : G × H →* K} {d : C → A × B}
    (hz : Function.Surjective ζ) (hd : Function.Injective d)
    {x x' : Family Λ A G} {y : Family M B H}
    {u v : Family (Λ × M) C K} (e : x.Same x')
    (hu : Restricts ζ d u x y) (hv : Restricts ζ d v x' y) : u.Same v := by
  constructor
  · rintro ⟨a,b⟩
    apply hd
    rw [hu.1,hv.1,e.1]
  · rintro ⟨a,b⟩
    exact ⟨matchOnCover hz (e.2 a).some (hu.2 a b).some (hv.2 a b).some⟩

/-- Change of representatives at fixed Cartan and weight lattice. -/
def iso (Λ A G : Type) [Group G] : Setoid (Family Λ A G) where
  r := Same
  iseqv := {
    refl := fun _ ↦ ⟨fun _ ↦ rfl,fun _ ↦ ⟨ContinuousLinearMap.id ℂ _,fun _ _ ↦ rfl,
      Topology.IsEmbedding.id,Function.surjective_id⟩⟩
    symm := fun h ↦ ⟨fun a ↦ (h.1 a).symm,fun a ↦ ⟨TypeAPacket.inverse (h.2 a).some⟩⟩
    trans := fun h k ↦ ⟨fun a ↦ (h.1 a).trans (k.1 a),
      fun a ↦ ⟨TypeAPacket.compose (h.2 a).some (k.2 a).some⟩⟩ }

end Family

/-- Choose one Cartan for the two readings of a standard parameter.
The class function is constant on a change of representatives. -/
structure Comparison (I : Type) where
  Hb : Type
  Hg : Type
  T : Type
  [bGroup : Group Hb]
  [gGroup : Group Hg]
  [tGroup : Group T]
  Λb : Type
  Λg : Type
  D : Type
  Db : Type
  Dg : Type
  ζ : Hb × Hg →* T
  onto : Function.Surjective ζ
  d : D → Db × Dg
  faithful : Function.Injective d
  gl : Family Λb Db Hb
  small : Family Λb Db Hb
  good : Family Λg Dg Hg
  left : Family (Λb × Λg) D T
  right : Family (Λb × Λg) D T
  basic : gl.Same small
  direct : Family.Restricts ζ d left gl good
  joined : Family.Restricts ζ d right small good
  label : Quotient (Family.iso (Λb × Λg) D T) → I

attribute [instance] Comparison.bGroup Comparison.gGroup Comparison.tGroup

namespace Comparison
variable {I : Type} (c : Comparison I)

def directLabel := c.label (Quotient.mk _ c.left)
def joinedLabel := c.label (Quotient.mk _ c.right)

theorem equal : c.directLabel = c.joinedLabel :=
  congrArg c.label (Quotient.sound
    (Family.compare c.onto c.faithful c.basic c.direct c.joined))

end Comparison

end Langlands

end BMSZ.Theory
