import CombUnipotent.Theory.GoodCharacterFiltered

/-! # Extending the scope by all geometric determinant laws -/

noncomputable section

namespace BMSZ.Theory.GoodCharacter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter GoodSingleton
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace.PolarOrbit
open _root_.ACResult _root_.ILS Orbit.MYD

/-- Every stage read directly by compact-stabilizer lines. -/
def Geometric (S : Stage) : Prop :=
  ∃ (d : S.toClassicalGroup.CoverData) (xs : DualPart), S.cycles = lines d xs

def expanded (D : LocalData) : LocalData := {D with
  cycleStages := {S | S ∈ D.cycleStages ∨ Geometric S} }

variable {D : LocalData} {M : Models}

instance expandedAssumptions [a : LocalAssumptions D] : LocalAssumptions (expanded D) where
  __ := a
  characterAction S hs := by
    rcases hs with hs | ⟨d,xs,h⟩
    · exact a.characterAction S hs
    · exact law d xs h

def catalog (b : Catalog D M) : Catalog (expanded D) M := fun s z h ↦
  {b s z h with registered := (b s z h).registered}

theorem registered (r : M.Registered D) : M.Registered (expanded D) :=
  ⟨r.categories,r.pairs⟩

variable [LocalAssumptions D] (b : Catalog D M) (r : M.Registered D) (k : Parameter)

theorem stage : (catalog b).stage k = b.stage k := rfl

theorem covered : (catalog b).stage k ∈ (expanded D).cycleStages :=
  Or.inr ⟨(b.realForm k).cover,bvCols k.xs (root k.s),rfl⟩

omit [LocalAssumptions D] in
theorem smoothness (h : b.Categories) : (catalog b).Categories := by
  intro s z v
  exact ⟨(h s z v).poly,(h s z v).count,(h s z v).complete,(h s z v).strong,
    (h s z v).derived,(h s z v).lines,(h s z v).twists⟩

theorem special : (catalog b).Special (registered r) k = b.Special r k := rfl

end BMSZ.Theory.GoodCharacter
