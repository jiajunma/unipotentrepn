import CombUnipotent.Orbit.Eigenflag.RegularBrackets
import CombUnipotent.Orbit.Eigenflag.OperatorValue

/-! # Polynomiality in the columns for every linear tensor coordinate -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open Module LinearMap MvPolynomial

variable {τ : Type*} {E V : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {b : E ≃ₗ[ℂ] (τ → ℂ)} {k : ℕ}
  {a : τ → TrivSqZeroExt ℂ ℂ} {v : Fin k → E → V} {w : Fin k → V}

/-- A determinant in polynomially varying columns. Only the
ordinary value is needed here. -/
theorem plucker_polynomial_at (hv : ∀ j, vector_value b a (v j) (w j))
    (L : Fin k → Dual ℂ V) :
    ∃ p : MvPolynomial τ ℂ, ∀ u, aeval (b u) p = plucker (fun j ↦ v j u) L := by
  let F (u : E) := Matrix.of fun i j ↦ L i (v j u)
  let N : Matrix (Fin k) (Fin k) (TrivSqZeroExt ℂ ℂ) :=
    Matrix.of fun i j ↦ (L i (v j 0),L i (w j))
  obtain ⟨p,hp,_⟩ := dual_value.det (F := F) (N := N) (fun i j ↦ hv j (L i))
  exact ⟨p,hp⟩

theorem bracket_span [FiniteDimensional ℂ V] (f : Dual ℂ (Brackets V k)) :
    f ∈ Submodule.span ℂ (Set.range (bracket_functional (V := V) (k := k))) := by
  have := brackets_finite (V := V) k
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  intro p hp
  have hz : p = 0 := AlternatingMap.ext fun L ↦
    LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hp L)
  exact hz.symm ▸ (LinearMap.ker f).zero_mem

/-- Thus every linear coordinate of the exterior vector admits a
polynomial formula, including coordinates in an arbitrary basis. -/
theorem plucker_polynomial [FiniteDimensional ℂ V]
    (hv : ∀ j, vector_value b a (v j) (w j)) (f : Dual ℂ (Brackets V k)) :
    ∃ p : MvPolynomial τ ℂ, ∀ u, aeval (b u) p = f (plucker (fun j ↦ v j u)) := by
  induction (bracket_span f) using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨L,rfl⟩ := hf
    exact plucker_polynomial_at hv L
  | zero => exact ⟨0,fun _ ↦ map_zero _⟩
  | add f g _ _ hf hg =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    exact ⟨p + q,fun u ↦ by rw [map_add,hp,hq,LinearMap.add_apply]⟩
  | smul c f _ hf =>
    obtain ⟨p,hp⟩ := hf
    exact ⟨C c * p,fun u ↦ by rw [map_mul,aeval_C,hp,LinearMap.smul_apply,smul_eq_mul]; rfl⟩

end BMSZ.Orbit.Eigenflag
