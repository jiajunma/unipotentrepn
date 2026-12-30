import CombUnipotent.Theory.GoodDifferentialRows

/-! # The full row from the two oscillator actions -/

noncomputable section

namespace BMSZ.Theory.GoodDifferential
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD

variable {S A : Stage} {x : ℕ} {xs : DualPart} {p : Paint (x :: xs)}
  (s : p.Realizes S) (u : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim) {U R : ClassicalGroup}
  (F : A.Family U R S.sig.kind (p.program s u hd).orbit A.signs)
  (same : F.S (picked (p.program s u hd)) = S.toClassicalGroup)
  (h : AmbientTests F) (z : Last p S) (X : Smooth A)
  (a : OscillatorAction S A (place F _ same)) (v : OrbitFrame S)

def theta :=
  make s u hd F X same (a.differential _ (incoming s u hd F) X) h z

def frame : RowFrame (theta s u hd F same h z X a) :=
  ⟨v,a.target,a.source,a.left,a.right,a.op,a.transpose⟩

/-- The scope asks for the two oscillator actions, the antipode
and the orbit tests in the prescribed single-group coordinates. -/
def Registered (D : LocalData) : Prop :=
  ∃ (q : OscillatorAction S A (place F _ same)) (w : OrbitFrame S),
    w ∈ D.orbitFrames S ∧ frame s u hd F same h z X q w ∈ D.adaptedLifts _

theorem registered_iff (D : LocalData) :
    Registered s u hd F same h z X D ↔
      ∃ δ : FamilyBounds.Differential (S := S) (place F _ same) (incoming s u hd F) X,
        RegisteredRow D (make s u hd F X same δ h z) := by
  constructor
  · rintro ⟨q,w,hw,hq⟩
    exact ⟨q.differential _ _ _,frame s u hd F same h z X q w,hq,hw⟩
  rintro ⟨δ,⟨q,w,w',hl,hr,op,ht⟩,hq,hv⟩
  let b : OscillatorAction S A (place F _ same) := ⟨w,w',hl,hr,op,ht⟩
  have eq := b.canonical _ _ _ δ
  refine ⟨b,q,hv,?_⟩
  change RowFrame.mk (t := make s u hd F X same
    (b.differential _ (incoming s u hd F) X) h z) q w w' hl hr op ht ∈ D.adaptedLifts _
  rw [← eq]
  exact hq

end BMSZ.Theory.GoodDifferential
