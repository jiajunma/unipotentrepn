import CombUnipotent.Howe.TraceChart

/-!
# The transpose of the adjoint in product coordinates

The contraction is for the very same coordinates that differentiate the
oscillator action. The inverse is recorded on the matrix side. The choice
of chart projection off the Lie algebra is immaterial.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Theory.GoodOscillator
open scoped Classical Matrix.Norms.Operator

variable {S : ClassicalGroup} {d : S.CoverData}

theorem chart_adjoint (g : S.G) (x y : Box (rank S))
    (h : matrixLie S y = S.native.represent g * matrixLie S x * S.native.represent g⁻¹) :
    basis S y = adjointOp S.matrix (S.native.cover.proj g) (basis S x) := by
  apply Subtype.ext
  apply (matrices S.space).injective
  rw [matrixLie_apply,matrixLie_apply] at h
  rw [h]
  change _ * _ * mat S.matrix (S.native.cover.proj g⁻¹) =
    matrices S.space (op S.matrix (S.native.cover.proj g) * _ * _)
  rw [map_inv S.native.cover.proj,map_mul,map_mul]
  rfl

theorem chart_coaction (g : S.G) (i : Fin (rank S)) (ξ y : Box (rank S))
    (h : matrixLie S y = S.native.represent g * matrixLie S (axis i) * S.native.represent g⁻¹) :
    coaction (realBasis S) g⁻¹ ξ i = ∑ j, ξ j * y j := by
  have he := chart_adjoint g (axis i) y h
  rw [basis_axis] at he
  unfold coaction coaxis
  rw [← map_inv,inv_inv,← he]
  have hh (j) : (realBasis S).repr (basis S y) j = y j :=
    congrFun ((realBasis S).equivFun.apply_symm_apply y) j
  simp only [hh]

theorem chart_contraction {c : ℂ} (hc : c ≠ 0) {ξ : Box (rank S)}
    (h : ∀ m : ℕ, 0 < m → m ≤ Module.finrank ℂ S.V →
      symbol S.sig (realBasis S) ξ c m = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : S.G, ∀ i : Fin (rank S), ∀ y : Box (rank S),
      matrixLie S y = S.native.represent g * matrixLie S (axis i) * S.native.represent g⁻¹ →
      ‖∑ j, ξ j * y j‖ < ε := by
  obtain ⟨g,hg⟩ := contract_small _ hc h hε
  refine ⟨g⁻¹,fun i y hy ↦ ?_⟩
  rw [← chart_coaction _ i ξ y hy,inv_inv]
  exact (norm_le_pi_norm _ _).trans_lt hg

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] {π : S.G →* (E →L[ℂ] E)}
  {D : Fin (rank S) → E →L[ℂ] E}

theorem characteristic_equations (a : CasselmanWallach d π)
    (h : ∀ i, Generates π ((coordinates d).d i) (D i)) :
    ∃ r : ℕ → ℕ,
      (∀ m, 0 < m → 0 < r m ∧ Expansion (fun i ↦ (D i).toLinearMap)
        (m*r m) 0 (traceFunction S.sig (realBasis S) m ^ r m)) ∧
      ∀ (c : ℂ), c ≠ 0 → ∀ ξ : Box (rank S),
        (∀ m : ℕ, 0 < m → m ≤ Module.finrank ℂ S.V →
          (traceFunction S.sig (realBasis S) m ^ r m) (fun i ↦ c * ξ i) = 0) →
        (0 : Box (rank S)) ∈ closure (Set.range fun g : S.G ↦ coaction (realBasis S) g ξ) := by
  have aux (m : ℕ) : ∃ r : ℕ, 0 < m → 0 < r ∧ Expansion (fun i ↦ (D i).toLinearMap)
      (m*r) 0 (traceFunction S.sig (realBasis S) m ^ r) := by
    by_cases hm : 0 < m
    · obtain ⟨r,hr⟩ := chart_equation a h hm
      exact ⟨r,fun _ ↦ hr⟩
    exact ⟨1,fun he ↦ (hm he).elim⟩
  choose r hr using aux
  exact ⟨r,hr,fun _ hc _ he ↦ equation_contract _ hc he⟩

end BMSZ.Howe.Scale
