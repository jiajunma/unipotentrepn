import CombUnipotent.Howe.CompactMetaplectic

/-!
# All compact two-row inputs of JAMS (3.16)

The full lift agrees with every prescribed positive integral
quotient. This is the analytic conclusion without a cycle test.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

variable {x y : ℕ} (P : Choices) (p : Paint [x,y]) [CompactSpace (SourceGroup p).G]

theorem passes_compact_two_all : Passes p := by
  by_cases e : y = x
  · subst y
    by_cases hm : p.kind = .M
    · exact passes_tie standard p hm
    exact passes_two_compact p (fun h ↦ (hm h).elim)
  exact passes_two_compact p (fun _ ↦ lt_of_le_of_ne (successive p).ordered e)

theorem compact_two_all :
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (row_rep P p)) ∧
    HasOrder (cover p.kind p.sign) (row_rep P p) (order p) ∧ row P p = integralRow p := by
  have t := passes_compact_two_all p
  obtain ⟨a,b,c,d⟩ := passes_analytic P p t
  exact ⟨a,b,c,d,(passes_full P p t).2⟩

variable (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
  (m : Measure (SourceGroup p).G) [m.IsHaarMeasure] (D : StepData p Q (prior P p) m)

theorem compact_two_match :
    Nonempty (Action.Match (row_rep P p) (afterIntegral p D)) ∧
    (afterIntegral p D).Simple ∧
    ∃ w u z v, (∫ k, D.J (inputAction p (prior P p) k w) z * Q.ω.coeff (1,k) u v ∂m) ≠ 0 := by
  have := (tail_smooth P p).poly
  have hi := D.injective_iff.mpr (SchrödingerPair.compact_kernel D.matrix D.paired)
  let e := rowIdentification P p D (tail_smooth P p) (tail_label P p) hi
  have s := TypeAPacket.matched_simple e (compact_two_all P p).1
  exact ⟨⟨e⟩,s,(two_nonzero P p Q m D).mp s⟩

end BMSZ.Howe.SmoothTower
