import CombUnipotent.Theory.SectionPair

/-! # Build determinant compatibility from the two flag actions and their full sections -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation
open scoped TensorProduct

namespace Langlands
variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {u : AmbientInduction D C h z L}
    {p : Sheet D (C.Unip xs s z)} {r : Sheet D (C.Residual xs s z)}

open SmoothInduction

/-- The two determinant characters on the given representatives,
followed by actual normalized induction at the same flag. -/
structure DetSections (u : AmbientInduction D C h z L)
    (p : Sheet D (C.Unip xs s z)) (r : Sheet D (C.Residual xs s z)) where
  t : FullTrace T s z
  hx : t.X ∈ D.characters (T.G s z)
  atlas : Paper.Atlas T s z t.X.cw
  δ : T.G s z →* ℂ
  χ : T.G s (reduced xs s z) →* ℂ
  closed : ∀ Y ∈ t.X.cw, GoodTower.twist δ Y ∈ t.X.cw
  target : ∀ a : C.Unip xs s z, CharacterIso (T.rep s z a.val)
    (T.rep s z (p.system.det a).val) δ
  residual : ∀ v : C.Residual xs s z, CharacterIso (T.rep s (reduced xs s z) v.val)
    (T.rep s (reduced xs s z) (r.system.det v).val) χ
  pair : ∀ x v, Pair (u.linear.rep x) (T.rep s (reduced xs s z) v.val)
    (T.rep s (reduced xs s z) (r.system.det v).val)
    (T.rep s z (u.ind (x,v))) (T.rep s z (u.ind (x,r.system.det v))) δ χ

def DetSections.models (k : DetSections u p r) : DetModels u p r where
  t := k.t
  hx := k.hx
  atlas := k.atlas
  δ := k.δ
  closed := k.closed
  basis a := GoodTower.matchOfEquiv (k.target a).e (k.target a).comm
  induced x v := ((k.pair x v).intertwiner (k.residual v)).some

end Langlands

end BMSZ.Theory
