import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The common cyclic vector argument in real Howe duality

Howe, *Transcending classical invariant theory*, Lemma 4.2. Compare Tpf-commutant
and Tpf-algebraic in the realreductivegroups manuscript. The first calculation
is algebraic. The second uses a finite-dimensional image, which is closed even
in a nonnormable Hausdorff topological vector space.
-/

noncomputable section
namespace BMSZ.Howe

open Module

section Commutant

variable {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- Cyclicity for the two concrete algebras identifies the entire commutant.
The algebras here can include the compact endomorphism factors. -/
theorem commutant (A B : Subalgebra ℂ (End ℂ F)) (e : F)
    (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    (ha : ∀ x : F, ∃ a ∈ A, a e = x) (hb : ∀ x : F, ∃ b ∈ B, b e = x) :
    Subalgebra.centralizer ℂ (B : Set (End ℂ F)) = A := by
  apply SetLike.ext
  intro t
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro ht
    obtain ⟨a, ha', he⟩ := ha (t e)
    have h : a = t := by
      apply LinearMap.ext
      intro x
      obtain ⟨b, hb', rfl⟩ := hb x
      exact (LinearMap.congr_fun (hc a ha' b hb') e).trans
        ((congrArg b he).trans (LinearMap.congr_fun (ht b hb') e))
    exact h ▸ ha'
  · exact fun ht b hb' ↦ (hc t ht b hb').symm

end Commutant

section Pencil

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- A pencil of maps on a common finite nonzero image has a singular member
when the second image lies inside the first. No dimension bound on the source is needed. -/
theorem singular_combination (f g : E →ₗ[ℂ] F)
    (hf : FiniteDimensional ℂ (LinearMap.range f))
    (hn : ∃ x, f x ≠ 0) (hr : LinearMap.range g ≤ LinearMap.range f) :
    ∃ c : ℂ, ∃ x, f x ≠ 0 ∧ g x = c • f x := by
  obtain ⟨x, hx⟩ := hn
  have : Nontrivial (LinearMap.range f) :=
    ⟨f.rangeRestrict x, 0, fun e ↦ hx (congrArg Subtype.val e)⟩
  let u := f.rangeRestrict
  let v := g.codRestrict (LinearMap.range f) fun z ↦ hr (LinearMap.mem_range_self g z)
  obtain ⟨s, hs⟩ := u.exists_rightInverse_of_surjective f.range_rangeRestrict
  let t := v.comp s
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue t
  obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
  have he : f (s y) = y.val := congrArg Subtype.val (LinearMap.congr_fun hs y)
  refine ⟨c, s y, ?_, ?_⟩
  · rw [he]
    exact fun h ↦ hy.2 (Subtype.ext h)
  rw [he]
  exact congrArg Subtype.val hy.apply_eq_smul

end Pencil

section Span

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

/-- Closed linear span of a family of translates. -/
def orbitSpan {ι : Type*} (v : ι → E) : Submodule ℂ E :=
  (Submodule.span ℂ (Set.range v)).topologicalClosure

theorem orbitSpan_le {ι : Type*} {v : ι → E} {S : Submodule ℂ E}
    (hc : IsClosed (S : Set E)) (h : ∀ i, v i ∈ S) : orbitSpan v ≤ S :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr
    (Set.range_subset_iff.mpr h)) hc

theorem mem_orbitSpan {ι : Type*} (v : ι → E) (i : ι) : v i ∈ orbitSpan v :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))

/-- To test a closed subspace on a sum of translates and a lower filtration
step, test the two families separately. -/
theorem cyclic_image {ι : Type*} {v : ι → E} {N : Submodule ℂ E}
    {x : E} (h : x ∈ (N ⊔ Submodule.span ℂ (Set.range v)).topologicalClosure)
    (u : E →ₗ[ℂ] F) (hu : Continuous u) {S : Submodule ℂ F}
    (hc : IsClosed (S : Set F)) (hn : ∀ z ∈ N, u z ∈ S) (hv : ∀ i, u (v i) ∈ S) :
    u x ∈ S :=
  show x ∈ S.comap u from
    Submodule.topologicalClosure_minimal _ (sup_le (show N ≤ S.comap u from hn)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hv))) (hc.preimage hu) h

end Span
end BMSZ.Howe
