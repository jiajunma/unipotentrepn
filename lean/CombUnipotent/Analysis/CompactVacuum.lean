import CombUnipotent.Analysis.CompactVacuumInput

/-! # Lemma 6.2 and the tensor identity using only the oscillator phase convention -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two
open MeasureTheory Heisenberg RootDensity QuotientDual Topology
open Heisenberg.TensorIdentification

variable {l m n : ℕ} {G H L Y : Type*}
  [Group G] [Group H] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
  [MeasurableSpace G] [MeasurableSpace H]
  {dh : Measure H} {dg : Measure G}
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {u : Y → Coord U.rank} {s : L → Coord R.rank}
  {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}
  {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ} {Ξ₀ : Coord R.rank → ℝ}
  {j : G →* L} {ι : Y →* L}
  {F : Realization B C O dh dg S T U R t r u s Ξ Ξ' Ξ₀}



def Normalization.ofOscillator
    (ht : T.kind = S.kind.dual) (hu : U.kind = S.kind.dual)
    (a : Standard F.middle) (b : Standard F.src) (c : Standard F.tgt) (d : Standard F.large)
    (P : Blocks F.src F.tgt F.large j ι)
    (x : Fock.OscillatorInput F.first) (y : Fock.OscillatorInput F.last)
    (z : Fock.OscillatorInput F.doubled) : Normalization F j ι :=
  Normalization.ofFock ht hu a b c d P (x.data a b) (y.data c a) (z.data d a)

theorem Fock.oscillator_tensor
    (a : Standard F.middle) (b : Standard F.src) (c : Standard F.tgt) (d : Standard F.large)
    (P : Blocks F.src F.tgt F.large j ι)
    (x : Fock.OscillatorInput F.first) (y : Fock.OscillatorInput F.last)
    (z : Fock.OscillatorInput F.doubled)
    {μ : ℝ} (h : Margins S T U μ) :
    ∃ X : Product l m ≃L[ℂ] Model n, Splits X O B C j ι :=
  (Normalization.ofOscillator (F := F) h.start h.stop a b c d P x y z).tensor h

end BMSZ.Analysis.Symplectic.Two
