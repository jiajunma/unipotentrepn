import CombUnipotent.Howe.CompactMean
import CombUnipotent.Analysis.StarExactExchange

/-!
# Compact coinvariants and fixed vectors

The normalized mean descends to the closed quotient. Its composite
with the quotient map in the other order is the identity, even
without a finite-dimensional hypothesis on the vector space.
-/

noncomputable section
namespace BMSZ.Howe.CompactSource
open Analysis Analysis.SectionTen MeasureTheory
open scoped Classical

variable {K E : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [SecondCountableTopology K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulLeftInvariant] [dk.IsMulRightInvariant]
  [NeZero dk] [AddCommGroup E] [Module ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E]
  [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  {r : K →* (E →L[ℂ] E)} (hr : ∀ x, Continuous fun k ↦ r k x)

def projection := (normalized_mean dk r hr).choose

theorem mean_eval (x) (L : E →L[ℂ] ℂ) :
    (∫ k, L (r k x) ∂dk) = (dk.real Set.univ : ℂ) • L (projection dk hr x) :=
  (normalized_mean dk r hr).choose_spec.1 x L

theorem mean_fixed (k x) : r k (projection dk hr x) = projection dk hr x :=
  (normalized_mean dk r hr).choose_spec.2.1 k x

theorem mean_invariant (k x) : projection dk hr (r k x) = projection dk hr x :=
  (normalized_mean dk r hr).choose_spec.2.2 k x

theorem mean_test (x) (L : E →L[ℂ] ℂ) (e : ∀ k, L (r k x) = L x) :
    L (projection dk hr x) = L x := by
  have hn : (dk.real Set.univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  have h := mean_eval dk hr x L
  simp only [e,integral_const,Complex.real_smul] at h
  exact mul_left_cancel₀ hn h.symm

theorem mean_id (x) (h : ∀ k, r k x = x) : projection dk hr x = x := by
  have := Moment.separating (X := E)
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    fun L ↦ mean_test dk hr x L (fun k ↦ congrArg L (h k))

theorem mean_comm (T : E →L[ℂ] E) (h : ∀ k x, T (r k x) = r k (T x)) (x) :
    T (projection dk hr x) = projection dk hr (T x) := by
  have hn : (dk.real Set.univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  have := Moment.separating (X := E)
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  apply mul_left_cancel₀ hn
  change (dk.real Set.univ : ℂ) • (L.comp T) (projection dk hr x) = (dk.real Set.univ : ℂ) • L (projection dk hr (T x))
  rw [← mean_eval,← mean_eval]
  simp only [ContinuousLinearMap.comp_apply,h]

theorem class_mean (x : E) : (relations r).mkQ (projection dk hr x) = (relations r).mkQ x := by
  have := Moment.separating_quotient (StarExact.relations_closed r)
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  refine mean_test dk hr x (L.comp (relations r).mkQL) (fun k ↦ ?_)
  exact congrArg L ((Submodule.Quotient.eq (relations r)).mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k,x,rfl⟩)))

theorem mean_kernel : (projection dk hr).toLinearMap.ker = relations r := by
  apply le_antisymm _ (StarExact.relations_le_ker r _ (projection dk hr).isClosed_ker
    (mean_invariant dk hr))
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (relations r).mkQ x = 0
  rw [← class_mean dk hr,show projection dk hr x = 0 from hx,map_zero]

def split : (E ⧸ relations r) →L[ℂ] E :=
  (relations r).liftQL (projection dk hr) (mean_kernel dk hr).ge

theorem split_mk (x) : split dk hr ((relations r).mkQ x) = projection dk hr x := rfl

theorem right_inverse : Function.RightInverse (split dk hr) (relations r).mkQ := by
  intro u
  obtain ⟨x,rfl⟩ := (relations r).mkQ_surjective u
  exact class_mean dk hr x

theorem range_split : Set.range (split dk hr) = {x | ∀ k, r k x = x} := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩ k
    obtain ⟨y,rfl⟩ := (relations r).mkQ_surjective u
    exact mean_fixed dk hr k y
  exact fun h ↦ ⟨(relations r).mkQ x,mean_id dk hr x h⟩

end BMSZ.Howe.CompactSource
