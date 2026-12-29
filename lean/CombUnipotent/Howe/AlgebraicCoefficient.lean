import CombUnipotent.Howe.AlgebraicIntegral

/-!
# Reproducing a vector of a locally finite algebraic action

This is the algebraic version of the right translation argument in
`Howe.Coefficient`. All duals are algebraic, including the final tests.
The ambient module can be infinite-dimensional.
-/

noncomputable section
namespace BMSZ.AC.Orbits
open Module MeasureTheory Analysis.SectionTen.HarishChandra Analysis.SectionTen.Moment.Fock

variable {K X Y : Type} [Group K] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
  [Module ℂ Y] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable (π : K →* End ℂ X) (v : X) (hc : weakContinuous π)
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulRightInvariant]

include hc in
theorem translate (D : Dual ℂ X) {w : X} (hw : w ∈ orbit π v) :
    ∃ L : Dual ℂ X, ∀ M : Dual ℂ X,
      (∫ k, D (π k⁻¹ v) * M (π k w) ∂μ) = ∫ k, L (π k⁻¹ v) * M (π k v) ∂μ := by
  have hi (F M : Dual ℂ X) (z : X) : Integrable (fun k ↦ F (π k⁻¹ v) * M (π k z)) μ :=
    (((hc v F).comp continuous_inv).mul (hc z M)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  induction hw using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, rfl⟩ := h
    refine ⟨D.comp (π a), fun M ↦ ?_⟩
    rw [← integral_mul_right_eq_self (μ := μ)
      (fun k ↦ (D.comp (π a)) (π k⁻¹ v) * M (π k v)) a]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun k ↦ ?_
    change _ = D ((π a * π (k*a)⁻¹) v) * M (π (k*a) v)
    rw [← map_mul,mul_inv_rev,mul_inv_cancel_left,map_mul]
    rfl
  | zero => exact ⟨0, fun M ↦ by simp⟩
  | add x y _ _ ax ay =>
    obtain ⟨L, hl⟩ := ax
    obtain ⟨R, hr⟩ := ay
    refine ⟨L + R, fun M ↦ ?_⟩
    simp only [map_add,LinearMap.add_apply,mul_add,add_mul]
    rw [integral_add (hi D M x) (hi D M y),hl M,hr M,integral_add (hi L M v) (hi R M v)]
  | smul a x _ ih =>
    obtain ⟨L, he⟩ := ih
    refine ⟨a • L, fun M ↦ ?_⟩
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_assoc]
    simp_rw [mul_left_comm (D _) a,integral_const_mul,he]

include hc in
theorem reproduce [FiniteDimensional ℂ (orbit π v)] [NeZero μ] :
    ∃ L : Dual ℂ X, ∀ M : Dual ℂ X,
      M v = ∫ k, L (π k⁻¹ v) * M (π k v) ∂μ := by
  let U := orbit π v
  let b := finBasis ℂ U
  choose D hD using fun i ↦ (b.coord i).exists_extend (p := U)
  choose L hL using fun i ↦ translate π v hc μ (D i) (b i).property
  let c : ℂ := μ.real Set.univ
  have hn : c ≠ 0 := Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  refine ⟨c⁻¹ • ∑ i, L i, fun M ↦ ?_⟩
  have ht (k : K) : (∑ i, D i (π k⁻¹ v) * M (π k (b i).val)) = M v := by
    let z : U := ⟨_,mem_orbit π k⁻¹ v⟩
    have he (i) : D i (π k⁻¹ v) = b.repr z i := DFunLike.congr_fun (hD i) z
    let T := M.comp ((π k).comp U.subtype)
    have h := congrArg T (b.sum_repr z)
    simp only [map_sum,map_smul,smul_eq_mul] at h
    simp_rw [he]
    refine h.trans ?_
    change M ((π k * π k⁻¹) v) = M v
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  have hi (F : Dual ℂ X) (u : X) : Integrable (fun k ↦ F (π k⁻¹ v) * M (π k u)) μ :=
    (((hc v F).comp continuous_inv).mul (hc u M)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ hi (L i) v)]
  simp_rw [← hL]
  rw [← integral_finsetSum _ (fun i _ ↦ hi (D i) _)]
  simp_rw [ht,integral_const,Complex.real_smul]
  exact (inv_mul_cancel_left₀ hn _).symm

end BMSZ.AC.Orbits
