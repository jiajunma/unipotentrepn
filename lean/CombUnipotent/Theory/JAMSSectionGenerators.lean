import CombUnipotent.Theory.JAMSSectionOperations

/-! # Subquotients from the Lie generator equations -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ BMSZ.Theory BMSZ.Theory.UnitaryLift BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS.TrivialWeight

theorem finite_quotient_of_surjective {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} [Nontrivial W] [FiniteDimensional ℂ W] (q : V →ₗ[ℂ] W) (hq :
    Function.Surjective q) (hi : ∀ x : f.Lie n, ∀ v, q (d (ι ℂ x) v) = e (ι ℂ x) (q v)) :
    FiniteLieSubquotient d := by
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, e, section_of_surjective q hq hi⟩

theorem finite_section_self {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] [FiniteDimensional ℂ V] (d : f.U n →ₐ[ℂ] Module.End ℂ V) :
    FiniteLieSubquotient d := by
  exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, d, lie_subquotient_self d⟩

theorem section_all {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W : Type}
    [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ] Module.End ℂ W}
    {S : Submodule ℂ V} {q : S →ₗ[ℂ] W} (hi : ∀ x : f.Lie n, SectionStep d e S q (ι ℂ x)) (u : f.U
    n) :
    SectionStep d e S q u := by
  have hu : u ∈ Algebra.adjoin ℂ (Set.range (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n)) := by
    rw [generators f n]
    simp
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨x, rfl⟩ := hx
      exact hi x
  | algebraMap z =>
      exact section_scalar S q z
  | add x y _ _ ha hb =>
      exact section_add ha hb
  | mul x y _ _ ha hb =>
      exact section_mul ha hb

theorem section_as_linear_source {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W :
    Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} (h : LieSubquotient d e) :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℂ P) (j : P →ₗ[ℂ] V) (r : P →ₗ[ℂ] W),
      Function.Injective j ∧ Function.Surjective r ∧ ∀ x : f.Lie n, ∀ v, ∃ w, j w = d (ι ℂ x) (j
      v) ∧ r w = e (ι ℂ x) (r v) := by
  obtain ⟨S, q, hq, hi⟩ := h
  exact ⟨S, inferInstance, inferInstance, S.subtype, q, S.subtype_injective, hq, hi⟩

theorem section_intertwines {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W :
    Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} {S : Submodule ℂ V} {q : S →ₗ[ℂ] W} {u : f.U n} (hu : SectionStep d e S q u) (v
    w : S) (hw : (w : V) = d u v) :
    q w = e u (q v) := by
  obtain ⟨w₁, h₁, h₂⟩ := hu v
  have h : w = w₁ := Subtype.ext (hw.trans h₁.symm)
  rw [h]
  exact h₂

theorem section_line_converse {n : ℕ} {xs : DualPart} (hs : xs.sum = n) {V : Type} [AddCommGroup V]
    [Module ℂ V] [Nontrivial V] {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V} (hk : Killed
    (linearValues xs) d) (hl : xs.length ≤ 1) :
    FiniteLieSubquotient d := by
  exact section_zero_lie_line ((single_row_killed_iff hs hl d).mp hk)

theorem section_linear_source {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W :
    Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} {P : Type} [AddCommGroup P] [Module ℂ P] (j : P →ₗ[ℂ] V) (hj :
    Function.Injective j) (r : P →ₗ[ℂ] W) (hr : Function.Surjective r) (hi : ∀ x : f.Lie n, ∀ v, ∃
    w, j w = d (ι ℂ x) (j v) ∧ r w = e (ι ℂ x) (r v)) :
    LieSubquotient d e := by
  let l : P ≃ₗ[ℂ] LinearMap.range j := LinearEquiv.ofInjective j hj
  refine ⟨LinearMap.range j, r.comp l.symm.toLinearMap, ?_, ?_⟩
  · intro y
    obtain ⟨v, rfl⟩ := hr y
    refine ⟨l v, ?_⟩
    change r (l.symm (l v)) = r v
    rw [l.symm_apply_apply]
  · intro x y
    obtain ⟨v, rfl⟩ := l.surjective y
    obtain ⟨w, hw, hq⟩ := hi x v
    refine ⟨l w, hw, ?_⟩
    change r (l.symm (l w)) = e (ι ℂ x) (r (l.symm (l v)))
    rw [l.symm_apply_apply, l.symm_apply_apply, hq]

theorem section_map_kernel {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W : Type}
    [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ] Module.End ℂ W}
    {S : Submodule ℂ V} {q : S →ₗ[ℂ] W} (hi : ∀ x : f.Lie n, SectionStep d e S q (ι ℂ x)) :
    ∀ x : f.Lie n, ∀ v ∈ (LinearMap.ker q).map S.subtype, d (ι ℂ x) v ∈ (LinearMap.ker q).map
      S.subtype := by
  rintro x _ ⟨v, hv, rfl⟩
  obtain ⟨w, hw, hwk⟩ := section_kernel (hi x) v hv
  exact ⟨w, hwk, hw⟩

theorem section_postquotient {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W :
    Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} (h : LieSubquotient d e) {P : Type} [AddCommGroup P] [Module ℂ P] {g : f.U n
    →ₐ[ℂ] Module.End ℂ P} (r : W →ₗ[ℂ] P) (hr : Function.Surjective r) (hi : ∀ x : f.Lie n, ∀ w, r
    (e (ι ℂ x) w) = g (ι ℂ x) (r w)) :
    LieSubquotient d g := by
  rcases h with ⟨S, q, hq, hgen⟩
  refine ⟨S, r.comp q, hr.comp hq, ?_⟩
  intro x v
  obtain ⟨w, hw, hqv⟩ := hgen x v
  refine ⟨w, hw, ?_⟩
  change r (q w) = g (ι ℂ x) (r (q v))
  rw [hqv, hi]

theorem lie_section_zero {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W : Type}
    [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ] Module.End ℂ W}
    (h : LieSubquotient d e) (hz : ∀ x : f.Lie n, d (ι ℂ x) = 0) :
    ∀ x : f.Lie n, e (ι ℂ x) = 0 := by
  obtain ⟨S, q, hq, hi⟩ := h
  intro x
  apply LinearMap.ext
  intro w
  have hw := section_annihilates (hi x) hq (fun v _ ↦ by rw [hz x] <;> rfl) w
  exact hw

end BMSZ.Theory.Paper.JAMS.Family
