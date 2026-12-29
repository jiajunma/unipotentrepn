import CombUnipotent.Analysis.ThetaInteraction

/-!
# A compact spectral bound from the trace of the tensor Casimir

Let a finite-dimensional compact module have scalar Laplacian z.
If the compact spectrum after tensoring stays above Re(z) minus a
fixed constant, then Re(z) is bounded, uniformly in that module.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap BMSZ.ClassicalSpace
open scoped Classical

variable {I V W : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem spectral_bound (T : Module.End ℂ V) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℂ, T.HasEigenvalue z → |z.re| ≤ c := by
  have hs := (Module.End.finite_hasEigenvalue T).image (fun z ↦ |z.re|)
  obtain ⟨c,hc⟩ := hs.bddAbove
  exact ⟨max c 0, le_max_right _ _, fun z hz ↦
    (hc (Set.mem_image_of_mem (fun z : ℂ ↦ |z.re|) hz)).trans (le_max_left _ _)⟩

omit [FiniteDimensional ℂ W] in
theorem pre_eigenvalue {A : Module.End ℂ V} {f : V →ₗ[ℂ] W} (hf : f ≠ 0)
    {z : ℂ} (h : ∀ x, f (A x) = z • f x) : A.HasEigenvalue z := by
  by_contra hn
  have hi : Function.Injective (A - z • (LinearMap.id : Module.End ℂ V) : Module.End ℂ V) := by
    rw [← LinearMap.ker_eq_bot]
    rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] at hn
    exact not_not.mp hn
  have ho := LinearMap.surjective_of_injective hi
  apply hf
  ext v
  obtain ⟨w,rfl⟩ := ho v
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,h,sub_self]
  rfl

variable {a : I → Module.End ℂ V} {b : I → Module.End ℂ W}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem commutes_mixed (b : I → Module.End ℂ W)
    (hc : ∀ i, Commute (laplace a) (a i)) :
    Commute (mixed a b) (homEnd (laplace a) 1) := by
  change mixed a b * _ = _ * mixed a b
  simp only [mixed,Finset.sum_mul,Finset.mul_sum,homEnd_mul,one_mul,mul_one]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(hc i).eq]

theorem mixed_eigenvalues {z v : ℂ} (hb : laplace b = z • LinearMap.id)
    (hc : ∀ i, Commute (laplace a) (a i)) (hv : (mixed a b).HasEigenvalue v) :
    ∃ u : ℂ, (laplace a).HasEigenvalue u ∧ ∀ t : ℂ,
      (laplace (fun i ↦ diagonal (a i) (t • b i))).HasEigenvalue
        (u + t*t*z + 2*t*v) := by
  obtain ⟨u,f,hf,he,hu⟩ := common_vector hv (commutes_mixed b hc)
  have he' (x : V) : f (laplace a x) = u • f x := DFunLike.congr_fun hu x
  refine ⟨u,pre_eigenvalue hf he', fun t ↦
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_,hf⟩⟩
  ext x
  rw [laplace_diagonal, he', hb, he, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.id_apply, add_smul, add_smul,
    mul_smul (t*t), mul_smul (2*t)]

theorem mixed_band {z v : ℂ} (hb : laplace b = z • LinearMap.id)
    (hc : ∀ i, Commute (laplace a) (a i))
    {c : ℝ} (hmax : ∀ u : ℂ, (laplace a).HasEigenvalue u → |u.re| ≤ c)
    {r : ℝ} (hlow : ∀ u : ℂ, (laplace (fun i ↦ diagonal (a i) (b i))).HasEigenvalue u →
      z.re - r ≤ u.re)
    (hpos : ∀ t : ℝ, ∀ u : ℂ,
      (laplace (fun i ↦ diagonal (a i) ((t:ℂ) • b i))).HasEigenvalue u → 0 ≤ u.re)
    (hv : (mixed a b).HasEigenvalue v) {s : ℝ} (hs : 0 < s) :
    -((r+c)/2) ≤ v.re ∧ v.re ≤ (c + s*s*z.re)/(2*s) := by
  obtain ⟨u,hu,he⟩ := mixed_eigenvalues hb hc hv
  have h₀ := (abs_le.mp (hmax u hu)).2
  constructor
  · have hl := hlow (u+z+2*v) (by simpa using he 1)
    rw [Complex.add_re,Complex.add_re,two_mul,Complex.add_re] at hl
    linarith
  have ht := hpos (-s) _ (he ((-s:ℝ):ℂ))
  rw [Complex.add_re,Complex.add_re,← Complex.ofReal_mul, Complex.re_ofReal_mul,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.re_ofReal_mul] at ht
  apply (le_div_iff₀ (by positivity : 0 < 2*s)).mpr
  linarith

end BMSZ.Analysis.SectionTen.HarishChandra
