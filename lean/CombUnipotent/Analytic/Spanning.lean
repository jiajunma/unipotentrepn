import CombUnipotent.Analytic.Highest

/-! # Semisimplicity of neutral elements -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module
variable {L : Type*} [LieRing L] {h e f : L}

/-- A neutral element in a finite-dimensional complex Lie algebra acts semisimply, including at zero. -/
theorem neutral_span [LieAlgebra ℂ L] [FiniteDimensional ℂ L] (t : Triple h e f) :
    Submodule.span ℂ (weights h) = ⊤ := by
  rcases t with t | ⟨rfl, _, _⟩
  · obtain ⟨he, hf⟩ := span_stable t
    apply span_from_highest L (toEnd ℂ L L e) (toEnd ℂ L L f)
      (Submodule.span ℂ (weights h)) he hf
      (image_kernel_disjoint t) (image_kernel_disjoint t.symm)
      (adjointAction t).nil
    intro x hx
    obtain ⟨n, hn⟩ : IsNilpotent (toEnd ℂ L L f) :=
      (adjointAction t).flip.nil
    apply pieces_weights h e ⊤ n
    exact highest_decomposition t ⊤ (fun _ _ => by simp) n
      (by simp) (LinearMap.mem_ker.mp hx) (by rw [hn]; rfl)
  · exact zero_span L

end BMSZ.Counting.Analytic
