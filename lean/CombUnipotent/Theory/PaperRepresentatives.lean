import CombUnipotent.Theory.PaperClasses
import CombUnipotent.Theory.CentralModels

/-! # Class representatives of the annihilator packets for the ten rows -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen TypeAPacket

namespace Paper

theorem typeA {G U : Type} [Group G] {n : ℕ} {F : Frame G n} {π : U → Action G}
    (c : F.Atlas π) (d : F.Differentiated) (k : Deck G) (xs : DualPart) :
    Representatives (F.Special k xs) (F.paper k xs π).rep where
  member x := x.property
  simple _ h := h.1.2.2
  onto _ h := c.realizes d h
  separate x y h := Subtype.ext (c.separate x.val y.val x.property.1.1 y.property.1.1
    x.property.1.2.2 y.property.1.2.2 h)

variable {T : Tower} {S : Stage} {C : Charts T} {s : Kind} {z : Signs}
    {u : Position C S s z} {cw : Set (Action (T.G s z))} {K : Set S.R}

/-- A system of representatives before imposing the deck or annihilator condition. -/
structure Atlas (T : Tower) (s : Kind) (z : Signs) (cw : Set (Action (T.G s z))) : Prop where
  mem : ∀ a, a ∈ T.cw s z → T.rep s z a ∈ cw
  complete : ∀ X ∈ cw, X.Simple → ∃ a ∈ T.cw s z, Nonempty (Action.Match X (T.rep s z a))
  separate : ∀ a b, T.Irr s z a → T.Irr s z b →
    Nonempty (Action.Match (T.rep s z a) (T.rep s z b)) → a = b

/-- The literal predicate of (2.2) on actions in the other six groups. -/
def Special (u : Position C S s z) (cw : Set (Action (T.G s z))) (K : Set S.R)
    (X : Action (T.G s z)) : Prop :=
  X ∈ cw ∧ X.Simple ∧ Genuine S.native.defining (u.pull X) ∧
    ∃ d : S.R →ₐ[ℂ] Module.End ℂ X.V, Compatible S.dirs (u.pull X) d ∧
      ∀ t ∈ K, ∀ v, d t v = 0

theorem other (c : Atlas T s z cw) (r : u.Differentiated) (K : Set S.R) :
    Representatives (Special u cw K) (u.packet K).rep where
  member x := by
    obtain ⟨a,⟨ha,hs⟩,hg,q,hk⟩ := x
    exact ⟨c.mem a ha,hs,hg,q.d,q.derived,fun t ht ↦ hk ht⟩
  simple _ h := h.2.1
  onto X h := by
    obtain ⟨hx,hs,hg,d,hd,hk⟩ := h
    obtain ⟨a,ha,⟨f⟩⟩ := c.complete X hx hs
    exact ⟨⟨a,Position.transfer r f ha hs hg hd hk⟩,⟨f⟩⟩
  separate x y h := Subtype.ext (c.separate _ _ x.property.1 y.property.1 h)

end Paper

end BMSZ.Theory
