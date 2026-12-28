import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryBoundary

/-! # Recovering the compact flag test from the actual simple family -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open ClassicalGroup.Family

open SiegelSeed SiegelBoundary SiegelDistribution
open Analysis.OpenCell.Compact Diagonal.Forms
open StarExact.IntegralTests
open scoped NNReal ENNReal
attribute [local instance] dk_inv dk_left locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

namespace OrdinaryFlag
variable (P : SiegelProblem)

theorem sees {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}
    (L : Functional Ω) (hi : Function.Injective L.view) : L.Sees := by
  intro E _ hn hs _
  by_contra! hz
  apply hn
  refine bot_unique fun x hx ↦ (Submodule.mem_bot _).mpr (hi ?_)
  rw [map_zero]
  apply ContinuousMap.ext
  intro b
  exact hz _ (hs b x hx)

theorem compact_test (j : Cases P.s P.xs) (hs : Linear P.s) :
    Nonempty (Test (P.family.d j).ambient) := by
  obtain ⟨ψ,hψ,⟨T⟩⟩ := boundary P j
  exact ⟨Orbital.functional T,(plane P).large,_,flag P hs hψ,Orbital.covariant T,
    sees _ (Orbital.separated T (plane P).decompose (P.family.simple j)),T.detects⟩

theorem criterion (j : Cases P.s P.xs) : Criterion (P.family.d j).ambient := by
  by_cases hs : P.s = .Cstar ∨ P.s = .Dstar
  · obtain ⟨ψ,_,⟨T⟩⟩ := boundary P j
    rw [Criterion,P.family.kind j,ite_eq_left hs]
    exact ⟨Orbital.finite_howe T (plane P).decompose (P.family.simple j),
      _,Orbital.spectrum (Orbital.upper P j)⟩
  rw [Criterion,P.family.kind j,ite_eq_right hs]
  exact ⟨Orbital.finite_length (P.family.simple j),
    Orbital.unique (P.family.simple j),compact_test P j hs⟩

theorem model (j : Cases P.s P.xs) (he : Appearing (P.family.S j).sig P.R.sig) :
    (Problem.mk (P.family.S j) P.R (P.family.phase j).middle (P.family.phase j).large
      he).Model :=
  ⟨_,_,⟨(P.family.d j).D₀⟩,(P.family.phase j).ambient.normalized _ _ he.matching,
    criterion P j⟩

end OrdinaryFlag
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
