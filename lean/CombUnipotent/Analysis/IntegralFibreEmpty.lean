import CombUnipotent.Analysis.IntegralFibreLocal

/-! # A missing joint orbit has zero fibre -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module TensorProduct MvPolynomial
open scoped Classical TensorProduct

variable {R A M W : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup W] [Module ℂ W]
  [Algebra (Poly W) A] [SMulCommClass R (Poly W) A]
  {I : Ideal R} {x : Module.End ℂ W}

theorem empty_fibre {N : Type*} [AddCommGroup N] [Module (Poly W) N]
    {p : A ⊗[R] M →ₗ[Poly W] N} (ho : Function.Surjective p)
    (hi : I ≤ Module.annihilator R M)
    (hem : I.map (algebraMap R A) ⊔ (point x).asIdeal.map (algebraMap (Poly W) A) = ⊤) :
    Subsingleton (Fibre N x) := by
  let q := multiple N (point x).asIdeal
  have hz (a : A) (y : M) : q.mkQ (p (a ⊗ₜ[R] y)) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (hem.ge (show a ∈ ⊤ from trivial))
    rw [add_tmul,map_add]
    apply q.add_mem
    · have hv' : v ∈ multiple A I := by rw [multiple,Ideal.smul_top_eq_map]; exact hv
      refine Submodule.smul_induction_on
        (p := fun z : A ↦ p (z ⊗ₜ[R] y) ∈ q) hv' ?_ ?_
      · intro r hr z _
        rw [TensorProduct.smul_tmul,Module.mem_annihilator.mp (hi hr),tmul_zero,map_zero]
        exact q.zero_mem
      · intro v w hv hw
        rw [add_tmul,map_add]
        exact q.add_mem hv hw
    · have hw' : w ∈ multiple A (point x).asIdeal := by
        rw [multiple,Ideal.smul_top_eq_map]
        exact hw
      refine Submodule.smul_induction_on
        (p := fun z : A ↦ p (z ⊗ₜ[R] y) ∈ q) hw' ?_ ?_
      · intro f hf z _
        rw [← smul_tmul',map_smul]
        exact Submodule.smul_mem_smul hf Submodule.mem_top
      · intro v w hv hw
        rw [add_tmul,map_add]
        exact q.add_mem hv hw
  have he (s : Fibre N x) : s = 0 := by
    obtain ⟨n,rfl⟩ := q.mkQ_surjective s
    obtain ⟨z,rfl⟩ := ho n
    induction z using TensorProduct.inductionOn with
    | tmul a y => exact hz a y
    | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  exact ⟨fun z w ↦ (he z).trans (he w).symm⟩

variable {ι : Type*} [Fintype ι]

theorem empty_ideal {I : Ideal (MvPolynomial ι ℂ)}
    (h : ∀ z : ι → ℂ, ∃ f ∈ I, aeval z f ≠ 0) : I = ⊤ := by
  have he : zeroLocus ℂ I = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨f,hf,hn⟩ := h z
    exact hn (mem_zeroLocus_iff.mp hz f hf)
  have hr := vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I
  rw [he,vanishingIdeal_empty] at hr
  have h1 : (1 : MvPolynomial ι ℂ) ∈ I.radical := hr.le (by trivial)
  obtain ⟨n,hn⟩ := h1
  rw [one_pow] at hn
  exact (Ideal.eq_top_iff_one _).mpr hn

theorem fibre_point {y : Module.End ℂ W}
    (h : ∀ f ∈ (point x).asIdeal, ev y f = 0) : y = x := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro w
  rw [map_sub]
  let f : Poly W := X w - C (w x)
  have hf : f ∈ (point x).asIdeal := by
    apply RingHom.mem_ker.mpr
    simp [ev,f]
  simpa [ev,f] using h f hf

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- There is no need to assume reducedness when there are no points. -/
theorem empty_joint (D : Set (Module.End ℂ V)) (ys : DualPart)
    (a : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (b : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
    (hem : ∀ z, Below ((b z).comp (a z)) ys → (a z).comp (b z) ≠ x) :
    (rankIdeal D ys).map (pullback a b) ⊔ (point x).asIdeal.map (pullback b a) = ⊤ := by
  apply empty_ideal
  intro z
  by_contra! h
  apply hem z
  · apply below_of_zero (D := D)
    intro f hf
    rw [← pullback_eval]
    exact h _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))
  · apply fibre_point
    intro f hf
    rw [← pullback_eval]
    exact h _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hf))

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
