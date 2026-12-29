import CombUnipotent.Analytic.SpecialInclusion
import CombUnipotent.Analytic.MatrixCompletion

/-! # Nilpotent representatives and adjoint weights in the trace kernel -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

theorem special_nilpotent_triple {ι : Type*} [Fintype ι] [DecidableEq ι] {e : SpecialLie ι} (he :
    IsNilpotent (specialIncl e)) :
    ∃ h f : SpecialLie ι, Triple h e f := by
  obtain ⟨h, f, r⟩ := matrix_nilpotent_represented he
  let h' : SpecialLie ι := ⟨h, matrix_neutral_trace r.1⟩
  let f' : SpecialLie ι := ⟨f, matrix_lowering_trace r.1⟩
  exact ⟨h', f', (special_triple_iff h' e f').mpr r.1⟩

theorem special_triple_nilpotent {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : SpecialLie ι} (t
    : Triple h e f) :
    IsNilpotent (specialIncl e) := by
  exact matrix_chain_nilpotent ((special_triple_iff h e f).mp t)

theorem special_triple_lower_nilpotent {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : SpecialLie
    ι} (t : Triple h e f) :
    IsNilpotent (specialIncl f) := by
  have htr : Triple (-h) f e := by
    rcases t with ht | ⟨hh, he, hf⟩
    · exact Or.inl ht.symm
    · refine Or.inr ?_
      simp [hh, he, hf]
  exact matrix_chain_nilpotent ((special_triple_iff (-h) f e).mp htr)

theorem special_nilpotent_lift {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hn :
    IsNilpotent X) :
    ∃ x : SpecialLie ι, specialIncl x = X := by
  obtain ⟨h, f, r⟩ := matrix_nilpotent_represented hn
  exact ⟨⟨X, matrix_raising_trace r.1⟩, rfl⟩

theorem special_triple_matrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    IsNilpotent X ↔ ∃ h e f : SpecialLie ι, Triple h e f ∧ specialIncl e = X := by
  constructor
  · intro hn
    obtain ⟨p, q, r⟩ := matrix_nilpotent_represented hn
    obtain ⟨H, E, F, hH, hE, hF⟩ := special_matrix_triple_lifts r.1
    refine ⟨H, E, F, ?_, hE⟩
    apply (special_triple_iff H E F).mpr
    rw [hH, hE, hF]
    exact r.1
  · rintro ⟨h, e, f, t, he⟩
    subst X
    exact matrix_chain_nilpotent ((special_triple_iff h e f).mp t)

theorem special_even_weights_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (h : SpecialLie ι) :
    EvenWeights h ↔ EvenWeights (specialIncl h) := by
  constructor
  · intro he
    apply (even_weight_vectors (specialIncl h)).mpr
    intro v hv a hav
    by_cases ha : a = 0
    · subst a
      exact ⟨0, by simp⟩
    · obtain ⟨w, hw⟩ := special_nonzero_weight_lifts ha hav
      have hw' : w ≠ 0 := by
        intro hw0
        apply hv
        rw [← hw, hw0, map_zero]
      have hwa : ⁅h, w⁆ = a • w := by
        apply (special_incl_weight_iff h w a).mp
        rw [hw]
        exact hav
      obtain ⟨n, hn⟩ := (even_weight_vectors h).mp he w hw' a hwa
      exact ⟨n, hn⟩
  · intro he
    exact pull_even (LieAlgebra.SpecialLinear.sl ι ℂ).incl special_incl_injective he

theorem special_nonzero_eigen_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (h : SpecialLie ι) {a :
    ℂ} (ha : a ≠ 0) :
    (∃ x : SpecialLie ι, x ≠ 0 ∧ ⁅h, x⁆ = a • x) ↔ ∃ X : Matrix ι ι ℂ, X ≠ 0 ∧ ⁅specialIncl h,
      X⁆ = a • X := by
  constructor
  · rintro ⟨x, hx, hcomm⟩
    refine ⟨specialIncl x, ?_, (special_incl_weight_iff h x a).mpr hcomm⟩
    intro hx0
    apply hx
    apply special_incl_injective
    rw [map_zero]
    exact hx0
  · rintro ⟨X, hX, hcomm⟩
    obtain ⟨w, hw⟩ := special_nonzero_weight_lifts ha hcomm
    refine ⟨w, ?_, (special_incl_weight_iff h w a).mp ?_⟩
    · intro hw0
      apply hX
      rw [← hw, hw0, map_zero]
    · rw [hw]
      exact hcomm

theorem special_triple_kernel_condition {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : SpecialLie
    ι} (t : Triple h e f) :
    IsNilpotent (Matrix.toLin' (specialIncl e)) ∧ IsNilpotent (Matrix.toLin' (specialIncl f)) := by
  have t' : Triple (-h) f e := by
    rcases t with ht | ⟨hh, he, hf⟩
    · exact Or.inl ht.symm
    · exact Or.inr (by simp [hh, he, hf])
  constructor
  · exact (matrix_chain_nilpotent_iff _).mpr
      (matrix_chain_nilpotent ((special_triple_iff h e f).mp t))
  · exact (matrix_chain_nilpotent_iff _).mpr
      (matrix_chain_nilpotent ((special_triple_iff (-h) f e).mp t'))

theorem special_weight_space_image {ι : Type*} [Fintype ι] [DecidableEq ι] (h : SpecialLie ι) {a :
    ℂ} (ha : a ≠ 0) :
    specialIncl '' {v : SpecialLie ι | ⁅h, v⁆ = a • v} = {V : Matrix ι ι ℂ | ⁅specialIncl h, V⁆
      = a • V} := by
  ext V
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (special_incl_weight_iff h x a).mpr hx
  · intro hV
    change ⁅specialIncl h, V⁆ = a • V at hV
    obtain ⟨x, hx⟩ := special_nonzero_weight_lifts ha hV
    refine ⟨x, ?_, hx⟩
    apply (special_incl_weight_iff h x a).mp
    rw [hx]
    exact hV

end BMSZ.Counting.Analytic
