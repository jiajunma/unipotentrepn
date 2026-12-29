import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Simultaneous weights and the strictly increasing height function -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Highest
open Module

theorem simultaneous_weight {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] {n : ℕ} (H : Fin n → Module.End ℂ V) (hc : ∀ i j, H i * H j = H j * H i) :
    ∃ μ : Fin n → ℂ, ∃ v : V, v ≠ 0 ∧ ∀ k, H k v = μ k • v := by
  classical
  have aux : ∀ s : Finset (Fin n), ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      [FiniteDimensional ℂ W] [Nontrivial W] (F : Fin n → Module.End ℂ W),
      (∀ i j, F i * F j = F j * F i) →
      ∃ μ : Fin n → ℂ, ∃ v : W, v ≠ 0 ∧ ∀ k ∈ s, F k v = μ k • v := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro W _ _ _ _ F _
      obtain ⟨v, hv⟩ := exists_ne (0 : W)
      exact ⟨0, v, hv, by simp⟩
    | @insert i s hi ih =>
      intro W _ _ _ _ F hF
      obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (F i)
      let p := Module.End.eigenspace (F i) a
      haveI : Nontrivial p :=
        Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp ha)
      have hp : ∀ j, ∀ x ∈ p, F j x ∈ p := by
        intro j x hx
        have hx' : F i x = a • x := Module.End.mem_eigenspace_iff.mp hx
        apply Module.End.mem_eigenspace_iff.mpr
        calc
          F i (F j x) = F j (F i x) := DFunLike.congr_fun (hF i j) x
          _ = a • F j x := by rw [hx', map_smul]
      let G : Fin n → Module.End ℂ p := fun j => (F j).restrict (hp j)
      have hG : ∀ j k, G j * G k = G k * G j := by
        intro j k
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact DFunLike.congr_fun (hF j k) (x : W)
      obtain ⟨μ, v, hv, he⟩ := ih p G hG
      refine ⟨Function.update μ i a, (v : W), ?_, ?_⟩
      · intro h
        exact hv (Subtype.ext h)
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [Function.update_self]
          exact Module.End.mem_eigenspace_iff.mp v.property
        · have hki : k ≠ i := by
            intro h
            exact hi (h ▸ hk)
          rw [Function.update_of_ne hki]
          exact congrArg (fun x : p => (x : W)) (he k hk)
  obtain ⟨μ, v, hv, he⟩ := aux Finset.univ V H hc
  exact ⟨μ, v, hv, fun k => he k (Finset.mem_univ k)⟩

theorem finite_weights {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
    (H : Fin n → Module.End ℂ V)  :
    {μ : Fin n → ℂ | ∃ v : V, v ≠ 0 ∧ ∀ k, H k v = μ k • v}.Finite := by
  have hfin : {μ : Fin n → ℂ | ∀ k, μ k ∈ spectrum ℂ (H k)}.Finite := by
    apply Set.Finite.pi'
    intro k
    exact Module.End.finite_spectrum (H k)
  apply hfin.subset
  rintro μ ⟨v, hv, h⟩ k
  have he : Module.End.HasEigenvector (H k) (μ k) v :=
    ⟨Module.End.mem_eigenspace_iff.mpr (h k), hv⟩
  exact (Module.End.hasEigenvalue_of_hasEigenvector he).mem_spectrum

theorem weight_raise {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (i j : Fin n)
    (H X : Module.End ℂ V) (k : Fin n) (μ : ℂ) (v : V) (hw : H v = μ • v)
    (hc : H * X - X * H = (if k = i then X else 0) - (if k = j then X else 0)) :
    H (X v) = (μ + (if k = i then 1 else 0) - (if k = j then 1 else 0)) • X v := by
  have h := congrArg (fun f : Module.End ℂ V => f v) hc
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    hw, map_smul, LinearMap.sub_apply] at h
  rw [sub_eq_iff_eq_add.mp h]
  split_ifs <;>
    simp only [LinearMap.zero_apply, sub_smul, add_smul, one_smul, zero_smul] <;>
    abel

theorem restrict_equation {V : Type} [AddCommGroup V] [Module ℂ V] (p : Submodule ℂ V)
    (A B C D : Module.End ℂ V) (ha : ∀ v ∈ p, A v ∈ p) (hb : ∀ v ∈ p, B v ∈ p)
    (hc : ∀ v ∈ p, C v ∈ p) (hd : ∀ v ∈ p, D v ∈ p) (h : A * B - B * A = C - D) :
    A.restrict ha * B.restrict hb - B.restrict hb * A.restrict ha = C.restrict hc - D.restrict hd := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  exact congrArg (fun f : Module.End ℂ V => f (v : V)) h

theorem stable_line {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}
    (X : ι → Module.End ℂ V) (hz : ∀ i, X i = 0) (v : V) (hv : v ≠ 0) :
    ∃ p : Submodule ℂ V, p ≠ ⊥ ∧ FiniteDimensional ℂ p ∧ ∀ i, ∀ w ∈ p, X i w ∈ p := by
  refine ⟨Submodule.span ℂ ({v} : Set V), ?_, ?_, ?_⟩
  · intro h
    have hmem : v ∈ Submodule.span ℂ ({v} : Set V) :=
      Submodule.subset_span (Set.mem_singleton v)
    rw [h] at hmem
    exact hv (by simpa using hmem)
  · exact FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v)
  · intro i w hw
    rw [hz i]
    exact Submodule.zero_mem _

end BMSZ.Theory.Paper.JAMS.Highest
