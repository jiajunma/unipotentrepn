import CombUnipotent.Analysis.IntegralMarkOrbitClassify
import CombUnipotent.Analysis.IntegralPolarBound

/-! # The null cone has no nonconstant invariant polynomial functions -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V G : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}

theorem scaled_orbit {x : Module.End ℂ V} (hx : x ∈ Q.p)
    (hn : IsNilpotent x) (a : ℂ) (ha : a ≠ 0) :
    ∃ k ∈ Q.complexK, k.conj x = a • x := by
  have hy := Q.p.smul_mem a hx
  have hn' : IsNilpotent (a • x) := by
    obtain ⟨m,hm⟩ := hn
    exact ⟨m,by rw [smul_pow,hm,smul_zero]⟩
  apply (Graded.same_iff hx hy hn hn').mp
  intro n b _
  have he (l : ℕ) : Q.kernelEnd (a • x) l b = Q.kernelEnd x l b := by
    ext y
    rw [Q.mem_kernelEnd,Q.mem_kernelEnd,smul_pow,LinearMap.smul_apply,
      smul_eq_zero,or_iff_right ha]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    change y ∈ LinearMap.range ((a^l) • x^l) ↔ y ∈ LinearMap.range (x^l)
    rw [LinearMap.range_smul _ _ (pow_ne_zero _ ha)]
  have h := Q.kernelEndPiece_add_finrank (a • x) n b
  have hu (l) := congrArg (fun S : Submodule ℂ V ↦ finrank ℂ S) (he l)
  rw [hu,hu] at h
  have := Q.kernelEndPiece_add_finrank x n b
  omega

omit [FiniteDimensional ℂ V] in
theorem scale_cont (x : Module.End ℂ V) (p : Poly V) :
    Continuous fun a : ℂ ↦ ev (a • x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [ev,eval_C]; exact continuous_const
  | add _ _ h h' => simp only [map_add]; exact h.add h'
  | mul_X _ u h =>
    simp only [map_mul]
    apply h.mul
    simp only [ev,eval_X,map_smul,smul_eq_mul]
    exact continuous_id.mul continuous_const

theorem null_constant {p : Poly V} (hi : ∀ k ∈ Q.complexK, ∀ x,
    ev (k.conj x) p = ev x p) :
    p - C (ev 0 p) ∈ Polarized.output Q xs := by
  intro x hx h
  have he := h xs.length
  simp only [powerRank,List.drop_length,List.sum_nil,nonpos_iff_eq_zero] at he
  have hn : IsNilpotent x := ⟨xs.length,LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)⟩
  have hm := Continuous.ext_on (dense_compl_singleton (0:ℂ)) (scale_cont x p)
    (show Continuous fun _ : ℂ ↦ ev x p from continuous_const)
    (fun a ha ↦ by
      obtain ⟨k,hk,h'⟩ := scaled_orbit hx hn a ha
      exact (congrArg (fun y ↦ ev y p) h'.symm).trans (hi k hk _))
  have hz := congrFun hm 0
  rw [zero_smul] at hz
  rw [map_sub,sub_eq_zero]
  exact hz.symm.trans (eval_C _).symm

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
