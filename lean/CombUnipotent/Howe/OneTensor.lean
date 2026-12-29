import CombUnipotent.Howe.OnePhase

/-!
# Nonzero lifts for the two smallest source dimensions

In dimension zero the tensor action is trivial. In dimension one
an involution has fixed vectors unless it acts everywhere by the
negative identity. Taking a single source coordinate in that case
would make the oscillator on the line scalar.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual StarExact.Decay
open scoped Classical ComplexConjugate
open BMSZ.Howe.CompactSource
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

namespace SchrödingerPair
variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
variable (P : SchrödingerPair S A)
open BMSZ.Howe.SmoothTower Symplectic.Two

local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

variable [Nontrivial E]

theorem diagonal_not_neg [T2Space E] [PolynormableSpace ℂ E] [FiniteDimensional ℂ E]
    (g : A.G) (h : ∀ c : ℂ, c ≠ 0 → ¬ ∀ u, P.sourceOperators g u = c • u) :
    ∃ z, P.diagonalSource π g z ≠ -z := by
  let b := Module.finBasis ℂ E
  let i : Fin (Module.finrank ℂ E) := ⟨0,Module.finrank_pos⟩
  let t := b.repr (π g (b i)) i
  by_contra! e
  have ht (u : Model P.dim) : t • P.sourceOperators g u = -u := by
    have v := congrArg (atIndex b i) (e (pureTensor (b i) u))
    rw [diagonal_pure,map_neg,index_pure,index_pure] at v
    simp only [Module.Basis.repr_self,Finsupp.single_eq_same,one_smul] at v
    exact v
  have hn : t ≠ 0 := by
    intro he
    have hz := ht (Vacuum.vector P.dim)
    rw [he,zero_smul,eq_comm,neg_eq_zero] at hz
    exact vector_nonzero _ hz
  apply h (-t⁻¹) (neg_ne_zero.mpr (inv_ne_zero hn))
  intro u
  rw [neg_smul,← smul_neg,← ht u,inv_smul_smul₀ hn]

theorem tensor_nonzero [T2Space E] [PolynormableSpace ℂ E] [FiniteDimensional ℂ E] :
    ∃ z : CompletedTensor E (Model P.dim), z ≠ 0 := by
  let b := Module.finBasis ℂ E
  let i : Fin (Module.finrank ℂ E) := ⟨0,Module.finrank_pos⟩
  refine ⟨pureTensor (b i) (Vacuum.vector P.dim),fun e ↦ vector_nonzero P.dim ?_⟩
  have h := congrArg (atIndex b i) e
  simpa only [index_pure,Module.Basis.repr_self,Finsupp.single_eq_same,one_smul,map_zero] using h

variable (a : CasselmanWallach P.source π)
include a

theorem nonzero_trivial (h : ∀ g z, P.diagonalSource π g z = z) [CompactSpace A.G] :
    Nontrivial (LiftSpace P.ω π) := by
  have := a.compact_finite
  have := a.separated
  have := a.poly
  obtain ⟨z,hz⟩ := P.tensor_nonzero (E := E)
  exact (P.compact_nonzero_iff a).mpr ⟨z,hz,fun g ↦ h g z⟩

theorem nonzero_zero_source (hd : A.sig.dim = 0) (hπ : Genuine A.native.defining π) :
    Nontrivial (LiftSpace P.ω π) := by
  have := A.compact_iff_rank.mpr (small_rank (by omega))
  exact P.nonzero_trivial a (P.zero_diagonal hd hπ)

theorem nonzero_orthogonal_line (hd : A.sig.dim = 1) (h : A.sig.kind ≠ .M)
    (hs : S.sig.dim ≠ 0) :
    Nontrivial (LiftSpace P.ω π) := by
  have := A.compact_iff_rank.mpr (small_rank hd.le)
  by_cases he : ∀ g : A.G, g = 1
  · exact P.nonzero_trivial a (fun g z ↦ by rw [he g,map_one];rfl)
  obtain ⟨g,hg⟩ := not_forall.mp he
  have := a.compact_finite
  have := a.separated
  have := a.poly
  obtain ⟨z,hz⟩ := P.diagonal_not_neg (π := π) g (P.line_not_scalar hd h hg hs)
  let D := P.diagonalSource π
  apply (P.compact_nonzero_iff a).mpr
  refine ⟨D g z + z,mt (add_eq_zero_iff_eq_neg.mp) hz,fun k ↦ ?_⟩
  rcases line_cases hd P.source h hg k with rfl|hk
  · rw [map_one];rfl
  subst k
  change D g _ = _
  rw [map_add,show D g (D g z) = (D g * D g) z from rfl,← map_mul,
    line_involution hd P.source h,map_one]
  exact add_comm _ _

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
