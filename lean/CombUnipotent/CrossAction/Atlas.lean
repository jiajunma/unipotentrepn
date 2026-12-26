import CombUnipotent.CrossAction.Frames

/-! # Recovering a bijection of cross-action orbits from parameter frames -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open Cartans
variable {G I J X Y Z : Type} [Group G] [Group I] [Group J]
  {B : OrbitTable I} {P : OrbitTable J} {T : OrbitTable G}
  [MulAction B.ambient X] [MulAction P.ambient Y] [MulAction T.ambient Z]

/-- The representatives in the character formula of Theorem 4.5. -/
structure Atlas (T : OrbitTable G) (Z : Type) [MulAction T.ambient Z] where
  base : T.C → Z
  hits (z : Z) : ∃ c, ∃ w : T.ambient, w • z = base c
  unique {a b : T.C} (w : T.ambient) : w • base a = base b → a = b
  stab (a : T.C) (w : T.ambient) : w ∈ T.stab a ↔ w • base a = base a

@[instance_reducible] def pairAction {G H X Y : Type} [Group G] [Group H] [MulAction G X] [MulAction H Y] :
    MulAction (G × H) (X × Y) where
  smul w z := (w.1 • z.1,w.2 • z.2)
  one_smul _ := Prod.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)

attribute [local instance] pairAction

namespace Atlas
variable {ι : B.ambient × P.ambient →* T.ambient} {m : X × Y → Z}
  (b : Atlas B X) (p : Atlas P Y) (t : Atlas T Z)
  (F : Frames ι m)

/-- Moving from the pasted parameter to a fixed orbit representative. -/
def matched (m : X × Y → Z) (u : B.C × P.C) : T.C :=
  (t.hits (m (b.base u.1,p.base u.2))).choose

def shift (m : X × Y → Z) (u : B.C × P.C) : T.ambient :=
  (t.hits (m (b.base u.1,p.base u.2))).choose_spec.choose

theorem shift_eq (u : B.C × P.C) :
    shift b p t m u • m (b.base u.1,p.base u.2) = t.base (matched b p t m u) :=
  (t.hits _).choose_spec.choose_spec

theorem matched_bijective (h : F.Oriented) : Function.Bijective (matched b p t m) := by
  constructor
  · intro u v he
    let w := (shift b p t m v)⁻¹ * shift b p t m u
    have hw : w • m (b.base u.1,p.base u.2) = m (b.base v.1,p.base v.2) := by
      unfold w
      rw [mul_smul,shift_eq,he,← shift_eq b p t v,inv_smul_smul]
    obtain ⟨⟨x,y⟩,hxy⟩ := F.preserves h.1 hw
    rw [← hxy,← F.cross] at hw
    have heq := F.injective hw
    exact Prod.ext (b.unique x (congrArg Prod.fst heq)) (p.unique y (congrArg Prod.snd heq))
  · intro c
    obtain ⟨⟨x,y⟩,w,hw⟩ := F.reaches h (t.base c)
    obtain ⟨a,g,hg⟩ := b.hits x
    obtain ⟨d,k,hk⟩ := p.hits y
    let u := (a,d)
    refine ⟨u,t.unique (w * (ι (g,k))⁻¹ * (shift b p t m u)⁻¹) ?_⟩
    rw [mul_smul,← shift_eq,inv_smul_smul,mul_smul]
    change w • (ι (g,k))⁻¹ • m (b.base a,p.base d) = _
    rw [← hg,← hk]
    change w • (ι (g,k))⁻¹ • m ((g,k) • (x,y)) = _
    rw [F.cross,inv_smul_smul,hw]

def orbits (h : F.Oriented) := Equiv.ofBijective _ (matched_bijective b p t F h)

end Atlas

end BMSZ.Counting.CrossAction
