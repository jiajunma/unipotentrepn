import CombUnipotent.Analytic.SpecialSpace
import CombUnipotent.Analytic.SpecialTrace
import CombUnipotent.Analytic.LieImages

/-! # Embedding the special linear Lie algebra -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

theorem special_incl_injective {ι : Type*} [Fintype ι] [DecidableEq ι]  :
    Function.Injective (specialIncl : SpecialLie ι →ₗ[ℂ] Matrix ι ι ℂ) := by
  intro x y h
  exact Subtype.ext h

theorem special_incl_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (x : SpecialLie ι) :
    (specialIncl x).trace = 0 := by exact x.property

theorem special_incl_range {ι : Type*} [Fintype ι] [DecidableEq ι]  :
    LinearMap.range (specialIncl : SpecialLie ι →ₗ[ℂ] Matrix ι ι ℂ) = LinearMap.ker
      (Matrix.traceLinearMap ι ℂ ℂ) := by
  apply Submodule.ext
  intro X
  constructor
  · rintro ⟨x, rfl⟩
    exact x.property
  · intro h
    exact ⟨⟨X, h⟩, rfl⟩

theorem special_incl_bracket {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : SpecialLie ι) :
    specialIncl ⁅x, y⁆ = ⁅specialIncl x, specialIncl y⁆ := by rfl

theorem special_incl_weight_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (h v : SpecialLie ι) (a :
    ℂ) :
    ⁅specialIncl h, specialIncl v⁆ = a • specialIncl v ↔ ⁅h, v⁆ = a • v := by
  constructor
  · intro H
    apply Subtype.ext
    exact H
  · intro H
    exact congrArg (fun x : SpecialLie ι ↦ x.val) H

theorem special_incl_lieFix {ι : Type*} [Fintype ι] [DecidableEq ι] (x : SpecialLie ι) :
    Submodule.comap specialIncl (lieFix (specialIncl x)) = lieFix x := by
  exact fix_preimage (LieAlgebra.SpecialLinear.sl ι ℂ).incl (fun _ _ h ↦ Subtype.ext h) x

theorem special_triple_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (h e f : SpecialLie ι) :
    Triple h e f ↔ Triple (specialIncl h) (specialIncl e) (specialIncl f) := by
  constructor
  · intro t
    exact map_triple (LieAlgebra.SpecialLinear.sl ι ℂ).incl t
  · intro t
    rcases t with t | ⟨hh, he, hf⟩
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · intro hh
        apply t.h_ne_zero
        rw [hh]
        exact map_zero specialIncl
      · exact Subtype.ext t.lie_e_f
      · exact Subtype.ext t.lie_h_e_nsmul
      · exact Subtype.ext t.lie_h_f_nsmul
    · exact Or.inr ⟨Subtype.ext hh, Subtype.ext he, Subtype.ext hf⟩

theorem special_matrix_triple_lifts {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι ℂ}
    (t : Triple h e f) :
    ∃ H E F : SpecialLie ι, specialIncl H = h ∧ specialIncl E = e ∧ specialIncl F = f := by
  exact ⟨⟨h, matrix_neutral_trace t⟩, ⟨e, matrix_raising_trace t⟩,
    ⟨f, matrix_lowering_trace t⟩, rfl, rfl, rfl⟩

theorem special_nonzero_weight_lifts {ι : Type*} [Fintype ι] [DecidableEq ι] {h v : Matrix ι ι ℂ}
    {a : ℂ} (ha : a ≠ 0) (hv : ⁅h, v⁆ = a • v) :
    ∃ w : SpecialLie ι, specialIncl w = v := by
  exact ⟨⟨v, matrix_weight_trace ha hv⟩, rfl⟩

theorem special_incl_continuous {ι : Type*} [Fintype ι] [DecidableEq ι]  :
    Continuous (specialIncl : SpecialLie ι →ₗ[ℂ] Matrix ι ι ℂ) := by
  exact continuous_subtype_val

end BMSZ.Counting.Analytic
