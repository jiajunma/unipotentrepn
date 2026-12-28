import CombUnipotent.Theory.WavefrontChainComparison

/-! # From a registered history to a common oscillator tower -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen Analysis.StarExact
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X Y : Smooth A} {x : ℕ} {xs : DualPart}
open Analysis (CompletedTensor Model pureTensor)
open Analysis.Heisenberg Analysis.RootDensity Analysis.SectionTen.Moment
open GoodTower

variable {T : Tower} {C : Charts T} {W : Tensors T} {p : Paint xs}

theorem Prefix.of_earlier {X : Smooth (L.obj p)} (h : W.Earlier C L p X) :
    Prefix W C L p X := by
  induction xs with
  | nil =>
    rw [Prefix]
    exact h.series
  | cons x xs ih =>
    have a := h.series
    rw [Tensors.Earlier,Stages.History] at h
    obtain ⟨_,Y,t,hy,ht,hreg,rfl⟩ := h
    rw [Prefix]
    exact ⟨a,fun hd ↦ ⟨Y,t,ih hy,ht,hreg hd,.refl _⟩⟩

theorem Prefix.of_registered {X : Smooth (L.obj p)} (h : RegisteredPrefix (W.bind C D) L p X) :
    Prefix W C L p X :=
  Prefix.of_earlier (Tensors.earlier h)

end BMSZ.Theory.WavefrontRow
