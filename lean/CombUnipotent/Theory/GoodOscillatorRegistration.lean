import CombUnipotent.Theory.GoodOscillatorAction

/-! # The scope of the quotient formed with canonical infinitesimal actions -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

variable {S A : Stage} {x : ℕ} {xs : DualPart} {p : Paint (x :: xs)}
  (s : p.Realizes S) (u : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim) {U R : ClassicalGroup}
  (F : A.Family U R S.sig.kind (p.program s u hd).orbit A.signs)
  (same : F.S (picked (p.program s u hd)) = S.toClassicalGroup)
  (h : AmbientTests F) (z : Last p S) (X : Smooth A)
  (v : ModelAt S) (w : ModelAt A) (hc : w.HarishChandra A.center)

theorem dual_type {S A : Stage} {x : ℕ} {xs : DualPart} {p : Paint (x :: xs)}
    (s : p.Realizes S) (u : p.tail.Realizes A) : A.sig.kind = S.sig.kind.dual := by
  rw [s.kind,u.kind,p.dual]

def rowAction : OscillatorAction S A (place F _ same) :=
  action _ (dual_type s u) v w hc

theorem differential (δ : FamilyBounds.Differential (S := S) (place F _ same)
    (incoming s u hd F) X) :
    δ = OscillatorAction.differential (place F _ same)
      (rowAction s u hd F same v w hc) (incoming s u hd F) X :=
  (rowAction s u hd F same v w hc).canonical _ _ _ δ

theorem scope_iff (D : LocalData) :
    (orbitFrame v ∈ D.orbitFrames S ∧
      frame s u hd F same h z X (rowAction s u hd F same v w hc) (orbitFrame v) ∈ D.adaptedLifts _) ↔
      ∃ δ : FamilyBounds.Differential (S := S) (place F _ same) (incoming s u hd F) X,
        RegisteredRow D (make s u hd F X same δ h z) := by
  rw [← GoodDifferential.registered_iff]
  constructor
  · exact fun h ↦ ⟨_,_,h⟩
  rintro ⟨q,t,ht,hq⟩
  rw [tests_unique (orbitFrame v) t,action_unique _ (rowAction s u hd F same v w hc) q]
  exact ⟨ht,hq⟩

end BMSZ.Theory.GoodOscillator
