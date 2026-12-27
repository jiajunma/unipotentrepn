import CombUnipotent.Theory.MixedParameterDetPair

/-! # One Levi projection and one Haar integration formula for every inducing pair -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Module

variable {T : Tower} {C : Charts T} {s : Kind} {z w : Signs} {S R : Stage}
  {P : Submodule ℂ S.V} {hp : Isotropic S.space P} {L : A.Linear}
  {o : hp.adapted.space.gradingSignature = R.signs}
  {e : L.quaternionic = quaternionic S.sig.kind} {n : finrank ℂ P = L.rows.sum}
  {c : S.toClassicalGroup.CoverData} {d : R.toClassicalGroup.CoverData}
  {F : GLUnitary.Family L} {u : Position C S s z} {v : Position C R s w}
  {A : Integration u P} {Z : L.model.U × C.Unip R.rows s w → Action (T.G s z)}

/-- In the covering case the same lift acts on every tensor product.
Both coordinates on the ordinary Levi are fixed by the flag. -/
inductive AtMatrix (hp : Isotropic S.space P) (o : hp.adapted.space.gradingSignature = R.signs)
    (e : L.quaternionic = quaternionic S.sig.kind) (n : finrank ℂ P = L.rows.sum)
    (c : S.toClassicalGroup.CoverData) (d : R.toClassicalGroup.CoverData)
    (F : GLUnitary.Family L) :
    {s : Kind} → (u : Position C S s z) → Position C R s w → Integration u P →
      (L.model.U × C.Unip R.rows s w → Action (T.G s z)) → Type 1 where
  | plain {s : Kind} {u : Position C S s z} {v : Position C R s w} {A : Integration u P}
      {Z : L.model.U × C.Unip R.rows s w → Action (T.G s z)} (hs : s ≠ .M)
      (m : ∀ x, Plain hp u v o e n d hs A F x.1 x.2.val (Z x)) :
      AtMatrix hp o e n c d F u v A Z
  | covered {u : Position C S .M z} {v : Position C R .M w} {A : Integration u P}
      {Z : L.model.U × C.Unip R.rows .M w → Action (T.G .M z)} (hr : L.quaternionic = false)
      (l : CoverLift hp u v o n c d)
      (m : ∀ x, Covered hp u v o n c d hr l A F x.1 x.2 (Z x)) :
      AtMatrix hp o e n c d F u v A Z

namespace AtMatrix
variable (a : AtMatrix hp o e n c d F u v A Z)

include a in
theorem atFlag (rows : R.rows = good S.rows s) (x : L.model.U × C.Unip R.rows s w) :
    AtFlag C S P z w F x.1 x.2.val u (Z x) := by
  cases a with
  | plain _ m => exact (m x).atFlag
  | covered _ _ m => exact (m x).atFlag rows

include a in
def ordinary (hs : s ≠ .M) (x : L.model.U × C.Unip R.rows s w) :
    Plain hp u v o e n d hs A F x.1 x.2.val (Z x) := by
  cases a with
  | plain _ m => exact m x
  | covered _ _ _ => exact (hs rfl).elim

end AtMatrix
end Flag

end BMSZ.Theory.MixedParameter
