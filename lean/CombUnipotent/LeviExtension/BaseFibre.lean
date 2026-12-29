import CombUnipotent.LeviExtension.BasePolynomial
import CombUnipotent.LeviExtension.BaseOrbit
import CombUnipotent.Analysis.IntegralTenSchur

/-! # Recovery on the real compact preimage of every classical cover -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open MeasureTheory

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable [FiniteDimensional ℂ V] [TopologicalSpace s.realCompact]
  (hc : CompactCoordinates s) (a : End ℂ V)

def compactEntry (i : V × V) : C(s.realCompact,ℂ) :=
  ⟨_,on_compact hc (entry_matrix s a i)⟩

variable [IsTopologicalGroup s.realCompact] [CompactSpace s.realCompact]
  [T2Space s.realCompact] [SecondCountableTopology s.realCompact]

/-- Polynomial recovery on the real compact group. The entry functions
include the entire orbit, with no restriction on the sheet of the lift. -/
theorem compact_recovery (ha : ∀ x, Q.J (a x) = a (Q.J x))
    (u : C(s.realCompact,ℂ)) (hu : FiniteDimensional ℂ (Howe.orbit (left s.realCompact) u))
    (h : ∀ k l : s.realCompact, fixes s a l.val → u (k*l) = u k) :
    u ∈ polynomials (compactEntry hc a) := by
  let := borel s.realCompact
  have : BorelSpace s.realCompact := ⟨rfl⟩
  let μ := Measure.haar (G := s.realCompact)
  have := Analysis.SectionTen.InductionStep.compact_right μ
  apply recover μ (compactEntry hc a) _ _ _ u hu
  · intro x y hxy
    have eq := (entries_equal s a x.val y.val).mp hxy
    have he := h x (x⁻¹*y) ((orbit_fibre s a x.val y.val).mp eq)
    simpa only [mul_inv_cancel_left] using he.symm
  · intro i
    have he : star (compactEntry hc a i) = compactEntry hc a (Q.J i.1,Q.J i.2) :=
      ContinuousMap.ext fun k ↦ entry_star s a ha k i
    rw [he]
    exact Algebra.subset_adjoin (Set.mem_range_self _)
  · intro i k
    have he : left s.realCompact k (compactEntry hc a i) =
        compactEntry hc a (s.rep k.val i.1,s.rep k.val i.2) :=
      ContinuousMap.ext fun x ↦ entry_left s a k.val x.val i
    rw [he]
    exact Algebra.subset_adjoin (Set.mem_range_self _)
  · exact fun i ↦ matrix_finite (entry_matrix s a i) _ (fun _ ↦ rfl)

end BMSZ.Theory.LeviExtension.CompactBase
