import CombUnipotent.Theory.GoodParameterSeed

/-! # Central action in rank zero from the Harish-Chandra coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

namespace Catalog
variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (k : Parameter) {xs : DualPart}

/-- The image of the coordinate system of the invariant center contains
the constants. This condition concerns the group before specialization. -/
def Constants : Prop := ∀ s z v c, ∃ i,
  (b s z v).center.incl i = algebraMap ℂ (b s z v).R c

theorem rank_zero (h : b.Constants) (hd : (b.stage k).sig.dim ≤ 1) (i : (b.stage k).Z) :
    (b.stage k).center.incl i =
      algebraMap ℂ (b.stage k).R ((b.stage k).center.character k.xs i) := by
  let χ := b.character k
  let F := (b.realForm k).F
  let x := (b.stage k).center.character k.xs i
  obtain ⟨j,hj⟩ := h k.s k.z k.valid x
  have he : F.inv j = algebraMap ℂ _ x :=
    Subtype.ext (((b.realForm k).input j).trans hj)
  have hχ : χ (F.inv j) = x := by rw [he,AlgHom.commutes]; rfl
  have hji : (b.stage k).center.character k.xs j =
      (b.stage k).center.character k.xs i :=
    ((b.realForm k).eval _ _ j).symm.trans hχ
  refine Eq.trans ((b.stage k).center.separates i j ?_) hj
  intro l hl
  have hz : (b.stage k).sig.dim / 2 = 0 := by omega
  have h₁ : l = [] := List.length_eq_zero_iff.mp (hl.trans hz)
  have h₂ : Center.point (Neutral.values k.xs) = [] :=
    List.length_eq_zero_iff.mp ((b.rank k).trans hz)
  unfold Center.character Center.eval at hji
  rw [h₂] at hji
  rw [h₁]
  exact hji.symm

theorem scalar (h : b.Constants) (p : Paint xs) (hd : (b.stages.obj p).sig.dim ≤ 1)
    (i : (b.stages.obj p).Z) :
    (b.stages.obj p).center.incl i =
      algebraMap ℂ (b.stages.obj p).R ((b.stages.obj p).center.character xs i) :=
  b.rank_zero (parameter p) h hd i

end Catalog

end BMSZ.Theory.GoodParameter
