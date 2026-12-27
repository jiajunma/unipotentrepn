import CombUnipotent.Theory.GoodParameterStage

/-! # Consistent coordinates and cycle predictions for the entire recursion -/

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

def inGroup : (b.stage k).G ≃* M.G (b.stage k).sig.kind (b.stage k).signs :=
  (b.realForm k).group

def move {S : Stage} (h : b.stage k = S) : S.G ≃* M.G S.sig.kind S.signs :=
  h ▸ b.inGroup k

def coords {S : Stage} (h : S ∈ Set.range b.stage) : S.G ≃* M.G S.sig.kind S.signs :=
  b.move h.choose h.choose_spec

theorem coords_at (h : b.stage k ∈ Set.range b.stage) : b.coords h = b.inGroup k := by
  have hm {l : Parameter} (e : b.stage l = b.stage k) :
      b.move l e = b.inGroup k := by
    obtain rfl := b.injective e
    rfl
  exact hm _

variable (r : M.Registered D)

def charts : Charts (M.tower r.stable) where
  models := Set.range b.stage
  fixed := by
    rintro _ _ ⟨k,rfl⟩ ⟨l,rfl⟩ h e q
    exact congrArg b.stage (b.unique k h e q)
  coords h := b.coords h

theorem position : Position (b.charts r) (b.stage k) k.s k.z :=
  ⟨⟨k,rfl⟩,b.kind k,b.signs k⟩

/-- Different paintings change only the marked cycle being predicted. -/
def stages : Stages where
  obj p := {b.stage (parameter p) with cycle := p.cycle}
  labels p := ⟨rfl,b.kind (parameter p),b.signs (parameter p),rfl⟩

theorem painted (p : Paint xs) : background (b.stages.obj p) = b.stage (parameter p) := rfl

theorem covers (p : Paint xs) : (b.stages.obj p).toClassicalGroup.CoverData :=
  (b.realForm (parameter p)).cover

theorem cycles (p : Paint xs) :
    (b.stages.obj p).cycles = lines (b.covers p) (SquareRoot.orbit p) := by
  rw [targetOrbit]
  rfl

def Pairs (M : Models) : Prop := ∀ {ys : DualPart} {y : ℕ} (p : Paint (y :: ys)),
  M.pair p.kind p.sign p.tail.sign

theorem coordinates (v : Pairs M) : Coordinates (b.charts r) b.stages :=
  ⟨fun p ↦ ⟨parameter p,rfl⟩,v⟩

end Catalog

end BMSZ.Theory.GoodParameter
