import CombUnipotent.Theory.JAMSSectionGenerators

/-! # Scalar operators and annihilator ideals on Lie subquotients -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ BMSZ.Theory BMSZ.Theory.UnitaryLift BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS.TrivialWeight

theorem killed_subquotient {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W : Type}
    [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ] Module.End ℂ W}
    {l : List ℤ} (hk : Killed l d) (h : LieSubquotient d e) :
    Killed l e := by
  obtain ⟨I, hI, ha⟩ := hk
  obtain ⟨S, q, hq, hi⟩ := h
  refine ⟨I, hI, ?_⟩
  intro u hu
  exact section_annihilates (section_all hi u) hq (fun v _ ↦ ha u hu v)

theorem lie_subquotient_scalar {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W :
    Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} (h : LieSubquotient d e) (u : f.U n) (z : ℂ) (hz : ∀ v, d u v = z • v) :
    ∀ w, e u w = z • w := by
  obtain ⟨S, q, hq, hi⟩ := h
  exact section_descends_scalar (section_all hi u) hq z hz

theorem linear_intertwines_iff {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W :
    Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} (q : V →ₗ[ℂ] W) :
    (∀ x : f.Lie n, ∀ v, q (d (ι ℂ x) v) = e (ι ℂ x) (q v)) ↔ ∀ u : f.U n, ∀ v, q (d u v) = e u
      (q v) := by
  constructor
  · intro hi
    have hm : ∀ x : f.Lie n, SectionStep d e ⊤ (q.comp (⊤ : Submodule ℂ V).subtype) (ι ℂ x) := by
      intro x v
      exact ⟨⟨d (ι ℂ x) v, Submodule.mem_top⟩, rfl, hi x v⟩
    intro u v
    exact section_intertwines (section_all hm u) ⟨v, Submodule.mem_top⟩ ⟨d u v, Submodule.mem_top⟩ rfl
  · intro hi x
    exact hi (ι ℂ x)

theorem section_all_intertwines {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W :
    Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} {S : Submodule ℂ V} {q : S →ₗ[ℂ] W} (hi : ∀ x : f.Lie n, SectionStep d e S q (ι
    ℂ x)) (u : f.U n) (v : S) :
    ∃ hv : d u v ∈ S, q ⟨d u v,hv⟩ = e u (q v) := by
  have hu := section_all hi u
  have hv := section_preserves hu v v.property
  exact ⟨hv, section_intertwines hu v ⟨d u v, hv⟩ rfl⟩

theorem section_descends_ideal {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W :
    Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} {S : Submodule ℂ V} {q : S →ₗ[ℂ] W} (hq : Function.Surjective q) (hi : ∀ x :
    f.Lie n, SectionStep d e S q (ι ℂ x)) (I : TwoSidedIdeal (f.U n)) (hz : ∀ u ∈ I, ∀ v ∈ S, d u v
    = 0) :
    ∀ u ∈ I, ∀ w, e u w = 0 := by
  intro u hu
  exact section_annihilates (section_all hi u) hq (hz u hu)

theorem section_full_iff {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W : Type}
    [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ] Module.End ℂ W}
    :
    LieSubquotient d e ↔ ∃ (S : Submodule ℂ V) (q : S →ₗ[ℂ] W), Function.Surjective q ∧ ∀ u :
      f.U n, SectionStep d e S q u := by
  constructor
  · rintro ⟨S, q, hq, hi⟩
    exact ⟨S, q, hq, section_all hi⟩
  · rintro ⟨S, q, hq, hall⟩
    exact ⟨S, q, hq, fun x ↦ hall (ι ℂ x)⟩

theorem section_lie_kernel {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {W : Type}
    [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ] Module.End ℂ W}
    {S : Submodule ℂ V} {q : S →ₗ[ℂ] W} (hi : ∀ x : f.Lie n, SectionStep d e S q (ι ℂ x)) (u : f.U
    n) :
    ∀ v ∈ (LinearMap.ker q).map S.subtype, d u v ∈ (LinearMap.ker q).map S.subtype := by
  exact generators_preserve_submodule _ (section_map_kernel hi) u

theorem section_representation_unique {f : Family} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {W : Type} [AddCommGroup W] [Module ℂ W] {d : f.U n →ₐ[ℂ] Module.End ℂ V} {e : f.U n →ₐ[ℂ]
    Module.End ℂ W} {S : Submodule ℂ V} {q : S →ₗ[ℂ] W} (hq : Function.Surjective q) (hi : ∀ x :
    f.Lie n, SectionStep d e S q (ι ℂ x)) {g : f.U n →ₐ[ℂ] Module.End ℂ W} (hg : ∀ x : f.Lie n,
    SectionStep d g S q (ι ℂ x)) :
    e = g := by
  apply AlgHom.ext
  intro u
  exact section_operator_unique (section_all hi u) hq (section_all hg u)

end BMSZ.Theory.Paper.JAMS.Family
