import CombUnipotent.Theory.FineCWChart
import CombUnipotent.Theory.FineCWInduce

/-! # Transfer compact regularity from a full CW atlas to the determinant kernel -/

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

/-- Return a native action to the group coordinates of the CW atlas. -/
def inChart (u : Position C S s z) (X : Action S.G) : Action (T.G s z) :=
  Langlands.pull u.group.symm.toMonoidHom X

omit [CompactSpace K] in
theorem recover {X : Action S.G} (h : Regular (u.group.toMonoidHom.comp f) (inChart u X)) :
    Regular f X := by
  apply summand (Y := X) h (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) (fun _ ↦ rfl)
  intro k x
  change X.act (f k) x = X.act (u.group.symm (u.group (f k))) x
  rw [u.group.symm_apply_apply]

variable {D : LocalData}
include hf in
theorem atlas (A : Atlas T) (c : u.SmoothBlock D) {X : Action S.G}
    (hx : inChart u X ∈ (A s z).cw) : Regular f X := by
  obtain ⟨r,hr,⟨m⟩⟩ := (A s z).complete _ hx
  exact recover f (matched (representative f hf (c.reg r hr)) m)

open FinalTwist

def extension (u : Position C S s z) (Y : Action (SpecialGroup S)) : Action (T.G s z) :=
  inChart u (induced (determinant S).val Y)

theorem finite_index (S : Stage) : Finite (Index (determinant S).val) :=
  finite _ (square S)

theorem restricted (A : Atlas T) (c : u.SmoothBlock D) (g : K →* SpecialGroup S)
    (hg : Continuous g) {Y : Action (SpecialGroup S)}
    (hy : extension u Y ∈ (A s z).cw) : Regular g Y :=
  summand (atlas ((SpecialGroup S).subtype.comp g)
    (continuous_subtypeVal.comp hg) A c (X := induced (determinant S).val Y) hy)
    (includeOrigin _ Y) (readOrigin _ Y) (left _ Y) (fun k ↦ intertwines _ Y (g k))

end BMSZ.Theory.FineCW
