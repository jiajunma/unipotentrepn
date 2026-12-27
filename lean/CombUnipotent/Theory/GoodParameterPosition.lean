import CombUnipotent.Theory.GoodParameterNegative

/-! # The group coordinates do not depend on a partition or a cycle -/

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

variable {D : LocalData} {M : Models} {s : Kind} {z : Signs}

def align (M : Models) {G : Type} [Group G] {t : Kind} {w : Signs}
    (e : G ≃* M.G s z) (h : s = t) (v : z = w) : G ≃* M.G t w := by
  subst t w
  exact e

def RealForm.chart (F : RealForm D M s z) : F.base.G ≃* M.G s z :=
  align _ F.group F.kind F.signs

namespace Catalog
variable [LocalAssumptions D]
  (b : Catalog D M) (r : M.Registered D) (k : Parameter)
  (c : ILS.MarkedCycle)

def marked : Stage := {b.stage k with cycle := c}

theorem shownAt : Position (b.charts r) (b.marked k c) k.s k.z :=
  ⟨⟨k,rfl⟩,b.kind k,b.signs k⟩

theorem group {S : Stage} (u : Position (b.charts r) S s z) :
    u.group = align M (b.coords (S := background S) u.valid) u.kind u.sign := by
  obtain ⟨_,rfl,rfl⟩ := u
  rfl

theorem sameGroup : (b.shownAt r k c).group = (b.realForm k).chart := by
  rw [group]
  change align M (b.coords (S := b.stage k) _) (b.kind k) (b.signs k) = _
  exact congrArg (fun w ↦ align M w (b.kind k) (b.signs k)) (b.coords_at k _)

/-- Check a statement for every chart and every cycle prediction. -/
theorem every {P : ∀ S t w, Position (b.charts r) S t w → Prop}
    (h : ∀ i f, P _ _ _ (b.shownAt r i f)) {S : Stage}
    (u : Position (b.charts r) S s z) : P _ _ _ u := by
  obtain ⟨⟨i,e⟩,hk,hz⟩ := u
  have eq : S = b.marked i S.cycle := by rw [marked,e]
  generalize S.cycle = f at eq
  subst S
  have e₁ := (b.kind i).symm.trans hk
  have e₂ := (b.signs i).symm.trans hz
  cases e₁
  cases e₂
  exact h i f

end Catalog

end BMSZ.Theory.GoodParameter
