import CombUnipotent.Analysis.ThetaTensorBounds

/-! # The tensor Laplacian identity and its polynomial bound pass to subquotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap BMSZ.ClassicalSpace

variable {K V E X I : Type} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
  {N M : Submodule ℂ E}

theorem Respects.laplace [Fintype I] {b : I → Module.End ℂ E}
    (h : ∀ i, Respects N M (b i)) : Respects N M (laplace b) :=
  ⟨laplace_stable (fun i ↦ (h i).1),laplace_stable (fun i ↦ (h i).2)⟩

namespace Factor
variable (F : Factor N M X) {b : I → Module.End ℂ E} {r : K →* Module.End ℂ E}
  {T : Module.End ℂ (V →ₗ[ℂ] E)}

theorem hom_commute (s : K →* Module.End ℂ V) (h : ∀ k, Respects N M (r k))
    (ht : Respects (maps V N) (maps V M) T) (hc : ∀ k, Commute T (homAction s r k)) (k : K) :
    Commute ((F.hom V).op T) (homAction s (F.induced r h) k) := by
  rw [← F.hom_action s h k]
  exact (F.hom V).commute ht (hom_respects (h k) (s k⁻¹)) (hc k)

variable [Fintype I]

theorem op_laplace (h : ∀ i, Respects N M (b i)) :
    F.op (laplace b) = laplace (fun i ↦ F.op (b i)) := by
  ext x
  change F.q (laplace b (F.j x)) = _
  simp only [laplace_apply,map_neg,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (F.project (h i) ((h i).2 _ (F.section_mem x))).symm

theorem commute_laplace (h : ∀ k, Respects N M (r k)) (hb : ∀ i, Respects N M (b i))
    (hc : ∀ k, Commute (laplace b) (r k)) (k : K) :
    Commute (laplace (fun i ↦ F.op (b i))) (F.induced r h k) := by
  rw [← F.op_laplace hb]
  exact F.commute (Respects.laplace hb) (h k) (hc k)

theorem hom_cancel {a : I → Module.End ℂ V} {J : Module.End ℂ V}
    (he : T + mirror J T = (2:ℂ) • mixed a b) :
    (F.hom V).op T + mirror J ((F.hom V).op T) =
      (2:ℂ) • mixed a (fun i ↦ F.op (b i)) := by
  ext f v
  have hi := congrArg F.q (DFunLike.congr_fun (DFunLike.congr_fun he (F.j.comp f)) v)
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_smul,map_add,mixed_apply,
    map_sum,mirror_apply] at hi ⊢
  exact hi

end Factor

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [T2Space E]
    {G : Type} [Group G] {π : G →* (E →L[ℂ] E)} {i : K →* G}

theorem finite_derivative {p : ℝ → K} {T : Module.End ℂ E}
    (ht : ∀ y (P : E →L[ℂ] ℂ), HasDerivAt (fun t ↦ P (π (i (p t)) y)) (P (T y)) 0)
    (hf : M ≤ StarExact.Decay.finiteSpace i π)
    (hs : ∀ k x, x ∈ M → π (i k) x ∈ M) (x : E) (hx : x ∈ M) : T x ∈ M := by
  let W := orbit (action i π) x
  have : FiniteDimensional ℂ W := hf hx
  have h : W ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact hs k _ hx
  apply h
  apply Moment.OrbitFibre.Covariants.test_mem
  intro P hp
  have he (t) : P (π (i (p t)) x) = 0 := hp _ (mem_orbit _ (p t) _)
  have hd := ht x P
  simp only [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

end BMSZ.Analysis.SectionTen.HarishChandra
