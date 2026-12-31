import CombUnipotent.Theory.FineQuaternionModel

/-! # One quaternionic parameter with the actual halved block sizes -/

noncomputable section

namespace BMSZ.Theory.FineQuaternion
open BMSZ.Orbit
open FineSections (toParabolic)
open GoodUnitary (Slots)
open CharacterSpace
open scoped Classical

open Analysis (Kind)
open Construction Analysis.SectionTen.InductionStep
open Counting.Continuation Langlands CharacterSpace
open Counting Counting.BlockSigns
variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {L : A.Linear} (b : BadModel D h L)
    (hq : quaternionic s = true)

omit hVogan hLinearModels in
include b hq in
theorem count : Nat.card L.model.U = 1 := by
  rw [A.Linear.count_eq b.member,Nat.card_congr (Equiv.cast b.source)]
  have hf : Bad.free s = false := by cases s <;> first | rfl | contradiction
  exact (Bad.card_GL h.gl_sorted (Bad.valid_gl h)).trans
    (by simp [Bad.glCount,hf])

def point : L.model.U := (Nat.card_eq_one_iff_unique.mp (count b hq)).2.some

omit hVogan hLinearModels in
theorem point_eq (x : L.model.U) : x = point b hq :=
  (singleton b.member (b.field.trans hq)).elim _ _

omit hVogan hLinearModels in
include b hq in
theorem blocks : GLUnitary.quaternionBlocks L.rows = (bad xs s).map (· / 2) :=
  ((GLUnitary.quaternionic_packet b.member (b.field.trans hq)).mp
    ⟨point b hq⟩).2.1.trans (congrArg (List.map (· / 2)) b.rows)

theorem inner (F : GLUnitary.Family L) (hF : F ∈ D.linearFamilies L) :
    Nonempty (GLUnitary.FromCharacter (GLUnitary.parabolic L.quaternionic L.rows) 1
      (F.rep (point b hq))) :=
  block b.member (b.field.trans hq) F hF _

end BMSZ.Theory.FineQuaternion
