import CombUnipotent.Theory.GoodIntegralOscillatorScope
import CombUnipotent.Theory.GoodIntegralOscillatorProblem
import CombUnipotent.Theory.GoodIntegralOscillatorPhases
import CombUnipotent.Theory.GoodIntegralOscillatorChoice
import CombUnipotent.Theory.SiegelVacuumKernel

/-! # The actual vacuum and the full lift of each test diagram -/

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

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}

open RootDensity ActualMargins

variable {A U : ClassicalGroup} {l m k κ : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n) (ha : Two.Appears S.sig A.sig U.sig k κ)
  (ph : d.Phases)

include d ha ph

theorem vacuum :
    proj (Symplectic.source d.ambient) (Vacuum.vector n) ≠ 0 := by
  rw [← SiegelVacuum.vector_eq]
  intro he
  exact SiegelVacuum.detects d ha ph
    (SiegelVacuum.relations_le d ha ((Submodule.Quotient.mk_eq_zero _).mp he))

/-- The ordinary and positive-dimensional quaternionic test diagrams
use one normalized comparison per pair of groups. -/
theorem of_model (he : Appearing S.sig R.sig)
    (h : (Problem.mk S R ph.middle ph.large he).Model) : Conclusion d.ambient := by
  obtain ⟨j,Ω,⟨D⟩,hp,hc⟩ := h
  let P : OscillatorChoice.Standard R S := ⟨j,Ω,D,ph.large,ph.middle,hp⟩
  let Q : OscillatorChoice.Standard R S :=
    ⟨n,d.ambient,d.D₀,ph.large,ph.middle,ph.ambient.normalized _ _ he.matching⟩
  obtain ⟨T,hT,ht⟩ := P.equivalent Q he.matching
  have hn : proj (Symplectic.source Ω) (Vacuum.vector j) ≠ 0 := by
    intro hz
    apply vacuum d ha ph
    have eq := descend_mk T ht (Vacuum.vector j)
    change T (Vacuum.vector j) = Vacuum.vector n at hT
    rw [hT] at eq
    exact eq.symm.trans ((congrArg (descend T ht) hz).trans (map_zero _))
  exact Rallis.change T ht (hc.result ⟨_,_,hn⟩)

theorem actual (h : ClassicalInput) (hs : 2 ≤ S.sig.dim) : Conclusion d.ambient :=
  of_model d ha ph (scope d ha hs) (h ph.middle ph.large (scope d ha hs))

theorem actual_kernel (h : ClassicalInput) (hs : 2 ≤ S.sig.dim) :
    (SiegelVacuum.average d ha).ker = relations (Symplectic.source d.ambient) :=
  SiegelVacuum.kernel d ha ph (actual d ha ph h hs).simple

end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
