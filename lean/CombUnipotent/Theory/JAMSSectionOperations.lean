import CombUnipotent.Theory.JAMSLieSubquotient

/-! # Operators on a quotient and its source subspace -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ BMSZ.Theory BMSZ.Theory.UnitaryLift BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS.TrivialWeight

theorem generators_preserve_submodule {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {d : f.U n →ₐ[ℂ] Module.End ℂ V} (S : Submodule ℂ V) (hs : ∀ x : f.Lie n, ∀ v ∈ S, d (ι ℂ x) v
    ∈ S) (u : f.U n) :
    ∀ v ∈ S, d u v ∈ S := by
  have hu : u ∈ Algebra.adjoin ℂ (Set.range (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n)) := by
    rw [generators f n]
    simp
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨x, rfl⟩ := hx
      exact hs x
  | algebraMap z =>
      intro v hv
      rw [d.commutes, Algebra.algebraMap_eq_smul_one]
      simpa using S.smul_mem z hv
  | add a b _ _ ha hb =>
      intro v hv
      rw [map_add, LinearMap.add_apply]
      exact S.add_mem (ha v hv) (hb v hv)
  | mul a b _ _ ha hb =>
      intro v hv
      rw [map_mul, Module.End.mul_apply]
      exact ha _ (hb v hv)

theorem lie_subquotient_self {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (d : f.U
    n →ₐ[ℂ] Module.End ℂ V) :
    LieSubquotient d d := by
  refine ⟨⊤, (⊤ : Submodule ℂ V).subtype, ?_, ?_⟩
  · intro v
    exact ⟨⟨v, Submodule.mem_top⟩, rfl⟩
  · intro x v
    exact ⟨⟨d (ι ℂ x) v, Submodule.mem_top⟩, rfl, rfl⟩

theorem section_add {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W : Type}
    [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ] Module.End ℂ W}
    {S : Submodule ℂ V} {q : S →ₗ[ℂ] W} {u t : f.U n} (hu : SectionStep d e S q u) (ht :
    SectionStep d e S q t) :
    SectionStep d e S q (u + t) := by
  intro v
  obtain ⟨w, hw, hw'⟩ := hu v
  obtain ⟨x, hx, hx'⟩ := ht v
  refine ⟨w + x, ?_, ?_⟩
  · change (w : V) + (x : V) = d (u + t) v
    rw [map_add, LinearMap.add_apply, hw, hx]
  · rw [map_add, hw', hx', map_add, LinearMap.add_apply]

theorem section_annihilates {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W :
    Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} {S : Submodule ℂ V} {q : S →ₗ[ℂ] W} {u : f.U n} (hu : SectionStep d e S q u)
    (hq : Function.Surjective q) (hz : ∀ v ∈ S, d u v = 0) :
    ∀ w, e u w = 0 := by
  intro w
  obtain ⟨v, rfl⟩ := hq w
  obtain ⟨x, hx, hqv⟩ := hu v
  have h : x = 0 := Subtype.ext (hx.trans (hz (v : V) v.property))
  rw [← hqv, h, map_zero]

theorem section_descends_scalar {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W :
    Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} {S : Submodule ℂ V} {q : S →ₗ[ℂ] W} {u : f.U n} (hu : SectionStep d e S q u)
    (hq : Function.Surjective q) (z : ℂ) (hz : ∀ v, d u v = z • v) :
    ∀ w, e u w = z • w := by
  intro w
  obtain ⟨v, rfl⟩ := hq w
  obtain ⟨x, hx, hqv⟩ := hu v
  have h : x = z • v := Subtype.ext (hx.trans (hz v))
  rw [← hqv, h, map_smul]

theorem section_kernel {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W : Type}
    [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ] Module.End ℂ W}
    {S : Submodule ℂ V} {q : S →ₗ[ℂ] W} {u : f.U n} (hu : SectionStep d e S q u) (v : S) (hv : v ∈
    LinearMap.ker q) :
    ∃ w : S, (w : V) = d u v ∧ w ∈ LinearMap.ker q := by
  obtain ⟨w, hw, hq⟩ := hu v
  refine ⟨w, hw, LinearMap.mem_ker.mpr ?_⟩
  rw [hq, LinearMap.mem_ker.mp hv, map_zero]

theorem section_mul {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W : Type}
    [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ] Module.End ℂ W}
    {S : Submodule ℂ V} {q : S →ₗ[ℂ] W} {u t : f.U n} (hu : SectionStep d e S q u) (ht :
    SectionStep d e S q t) :
    SectionStep d e S q (u * t) := by
  intro v
  obtain ⟨w, hw, hq⟩ := ht v
  obtain ⟨x, hx, hxq⟩ := hu w
  refine ⟨x, ?_, ?_⟩
  · rw [hx, hw, map_mul, Module.End.mul_apply]
  · rw [hxq, hq, map_mul, Module.End.mul_apply]

theorem section_of_surjective {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W :
    Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} (q : V →ₗ[ℂ] W) (hq : Function.Surjective q) (hi : ∀ x : f.Lie n, ∀ v, q (d (ι
    ℂ x) v) = e (ι ℂ x) (q v)) :
    LieSubquotient d e := by
  refine ⟨⊤, q.comp (⊤ : Submodule ℂ V).subtype, ?_, ?_⟩
  · intro w
    obtain ⟨v, hv⟩ := hq w
    exact ⟨⟨v, Submodule.mem_top⟩, hv⟩
  · intro x v
    exact ⟨⟨d (ι ℂ x) v, Submodule.mem_top⟩, rfl, hi x v⟩

theorem section_operator_unique {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W :
    Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} {S : Submodule ℂ V} {q : S →ₗ[ℂ] W} {u : f.U n} (hu : SectionStep d e S q u)
    (hq : Function.Surjective q) {g : f.U n →ₐ[ℂ] Module.End ℂ W} (hg : SectionStep d g S q u) :
    e u = g u := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hq y
  obtain ⟨v, hv, hv'⟩ := hu x
  obtain ⟨w, hw, hw'⟩ := hg x
  have he : v = w := Subtype.ext (hv.trans hw.symm)
  rw [← hv', ← hw', he]

theorem section_preserves {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W : Type}
    [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ] Module.End ℂ W}
    {S : Submodule ℂ V} {q : S →ₗ[ℂ] W} {u : f.U n} (hu : SectionStep d e S q u) :
    ∀ v ∈ S, d u v ∈ S := by
  intro v hv
  obtain ⟨w, hw, _⟩ := hu ⟨v, hv⟩
  change (w : V) = d u v at hw
  rw [← hw]
  exact w.property

theorem section_scalar {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W : Type}
    [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ] Module.End ℂ W}
    (S : Submodule ℂ V) (q : S →ₗ[ℂ] W) (z : ℂ) :
    SectionStep d e S q (algebraMap ℂ (f.U n) z) := by
  intro v
  refine ⟨z • v, ?_, ?_⟩
  · simp [d.commutes, Algebra.algebraMap_eq_smul_one, map_smul]
  · simp [e.commutes, Algebra.algebraMap_eq_smul_one, map_smul]

theorem section_zero_lie_line {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [Nontrivial V] {d :
    Family.linear.U n →ₐ[ℂ] Module.End ℂ V} (hz : ∀ x : Family.linear.Lie n, d (ι ℂ x) = 0) :
    FiniteLieSubquotient d := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let S := Submodule.span ℂ ({v} : Set V)
  have hn : S ≠ ⊥ := by
    intro h
    have hm : v ∈ S := Submodule.subset_span (Set.mem_singleton _)
    rw [h, Submodule.mem_bot] at hm
    exact hv hm
  have hnt : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hn
  have hfd : FiniteDimensional ℂ S :=
    Module.Finite.span_of_finite ℂ (Set.finite_singleton v)
  let e := (Algebra.ofId ℂ (Module.End ℂ S)).comp (augmentation n)
  refine ⟨S, inferInstance, inferInstance, hnt, hfd, e, S, LinearMap.id,
    fun w ↦ ⟨w, rfl⟩, ?_⟩
  intro x w
  refine ⟨0, ?_, ?_⟩
  · rw [hz x] <;> rfl
  · have he : e (ι ℂ x) = 0 := by
      change Algebra.ofId ℂ (Module.End ℂ S) (augmentation n (ι ℂ x)) = 0
      rw [augmentation_gen, map_zero]
    rw [he] <;> rfl

end BMSZ.Theory.Paper.JAMS.Family
