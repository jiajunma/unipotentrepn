import CombUnipotent.Theory.MixedParameterCoveredChange

/-! # A simultaneous change of the linear representatives on the same parabolic -/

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

namespace AtMatrix
variable {F' : GLUnitary.Family L} (a : AtMatrix hp o e n c d F u v A Z)
  (i : ∀ x, Action.Match (F.rep x) (F'.rep x))

def change : AtMatrix hp o e n c d F' u v A Z := by
  cases a with
  | plain hs m => exact .plain hs (fun x ↦ (m x).change (i x.1))
  | covered hr l m => exact .covered hr l (fun x ↦ (m x).change (i x.1))

theorem change_full (hs : s ≠ .M) (x : L.model.U × C.Unip R.rows s w)
    (h : (a.ordinary hs x).model.Full) : ((a.change i).ordinary hs x).model.Full := by
  cases a with
  | plain _ m => exact (m x).change_full (i x.1) h
  | covered _ _ _ => exact (hs rfl).elim

end AtMatrix
end Flag

end BMSZ.Theory.MixedParameter
