import CombUnipotent.Theory.GoodParameterSigns

/-! # The component characters of the tower -/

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
  (b : Catalog D M) (r : M.Registered D) (k : Parameter)

variable {b} (a : b.Categories)

def component (s : Kind) (z : Signs) (n : Bool) : M.G s z →* ℂ :=
  (signAt a s z n).choose

theorem compactValues {S : Stage} {s z} (u : Position (b.charts r) S s z) (n : Bool) :
    OrthogonalSign S → ∀ g : S.native.K, component a s z n (u.group g.val) = value S n g.val := by
  apply b.every r _ u
  intro i c e g
  rw [b.sameGroup]
  exact (signAt a i.s i.z n).choose_spec.2.2 i.xs i.orbit i.form e g

/-- No character or permutation on the tower labels is specified. -/
def components : Components (b.charts r) (M.representatives r.stable) where
  det s z := component a s z false
  neg s z := component a s z true
  det_sq s z := (signAt a s z false).choose_spec.1
  neg_sq s z := (signAt a s z true).choose_spec.1
  det_closed s z := (signAt a s z false).choose_spec.2.1
  neg_closed s z := (signAt a s z true).choose_spec.2.1
  pull_det u := compactValues r a u false
  pull_neg u := compactValues r a u true

end Catalog

end BMSZ.Theory.GoodParameter
