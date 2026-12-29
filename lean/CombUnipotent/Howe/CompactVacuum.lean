import CombUnipotent.Howe.CompactTie
import CombUnipotent.Howe.OneSpace
import CombUnipotent.Analysis.CompactVacuumCriterion

/-!
# The negative determinant and the two normalized vacuum actions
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
open OrthogonalSum Symplectic.Two

theorem definite_negative (A : ClassicalGroup) (hq : A.sig.q = 0) (g : A.G) :
    negativeDet A g = 1 := by
  have h : Module.End.eigenspace A.space.S (1 : ℂ) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [A.rank,Signature.dim,hq,add_zero]
    exact congrArg Prod.fst A.native.matched.signature
  have e : A.space.S = 1 := by
    ext x
    have hx : x ∈ Module.End.eigenspace A.space.S (1 : ℂ) := by rw [h]; trivial
    simpa using Module.End.mem_eigenspace_iff.mp hx
  have hp : plus A.space = 1 := by
    rw [plus,e,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  unfold negativeDet OrthogonalSum.negative
  rw [hp,minus,e,sub_self,smul_zero,
    LinearMap.comp_zero,add_zero,map_one]

theorem definite_post {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
    [CompactSpace (TargetGroup p).G] (hq : (TargetGroup p).sig.q = 0)
    (g : (TargetGroup p).G) : (post p).val g = 1 := by
  cases e : p.after with
  | false => rw [post_off p e]; rfl
  | true =>
    exact ((post_on p e).2.2 ⟨g,(TargetGroup p).compact_mem_maximal g⟩).trans
      (definite_negative _ hq g)

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

theorem source_vacuum_fixed [CompactSpace A.G] (h : ¬unitaryGrade A.sig.kind) (g : A.G) :
    P.sourceOperators g (Vacuum.vector P.dim) = Vacuum.vector P.dim := by
  have hg := A.compact_mem_maximal g
  have e := Two.Fock.trivial_right _ _ P.normalized h g hg
  exact (Two.Fock.vacuum_line P.model S.native.K.one_mem hg).1.trans
    (by rw [e,one_smul])

theorem target_vacuum_fixed [CompactSpace S.G] (h : ¬unitaryGrade S.sig.kind) (g : S.G) :
    (Symplectic.target P.ω).act g (Vacuum.vector P.dim) = Vacuum.vector P.dim := by
  have hg := S.compact_mem_maximal g
  have e := Two.Fock.trivial_left _ _ P.normalized h g hg
  exact (Two.Fock.vacuum_line P.model hg A.native.K.one_mem).1.trans
    (by rw [e,one_smul])

end BMSZ.Howe.SmoothTower
