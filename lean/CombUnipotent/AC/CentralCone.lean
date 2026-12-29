import CombUnipotent.AC.TraceLeading
import CombUnipotent.AC.TraceSupport
import CombUnipotent.Theory.CentralKernel

/-! # Nilpotence of the symbols for every finite-length classical module -/

noncomputable section
namespace BMSZ.AC.PowerTraces
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit Symbols
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V}

open ClassicalOrbit

theorem cone_of_traces {d : ℕ} {e : Basis (Fin d) ℂ V}
    (hc : Central e Q) (hl : Leading e Q) : CentralCone Q := by
  intro χ J hj ξ hξ
  apply detection V
  intro n
  let z : Subalgebra.center ℂ (algebra Q) := ⟨ordered e Q (n+1),hc (n+1)⟩
  exact (hl (n+1) (Nat.succ_pos _)).2.2 J (χ z)
    (BMSZ.Theory.Central.relation_mem hj z) ξ hξ

theorem central_cone (Q : ClassicalSpace V) : CentralCone Q :=
  cone_of_traces (central (finBasis ℂ V) Q) (leading (finBasis ℂ V) Q)

/-- Issue 235. The only PBW input about simple modules here is the
central character. No orbit hypothesis occurs in this proof. -/
theorem nilpotent_symbols {G : Type} [Group G] (s : Cover G Q) : HC.NilpotentSymbols s :=
  nilpotent_of_cone (central_cone Q) s

end BMSZ.AC.PowerTraces
