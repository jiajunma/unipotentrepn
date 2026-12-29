import CombUnipotent.AC.ShortSkew

/-! # Spanning by skew matrices of small nilpotency index and central elements -/

noncomputable section
namespace BMSZ.AC.Growth
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open BMSZ.Theory.MixedBound Symbols Fock

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {Q : ClassicalSpace V}

/-- The third basis vector is used only when it exists. -/
theorem with_third {n : ℕ} (b : Basis (Fin n) ℂ V) (hb : Q.B.IsOrthoᵢ b)
    {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    elementary Q (b i) (b j) ∈ Submodule.span ℂ (short Q) := by
  have hk : Q.B (b k) (b k) ≠ 0 :=
    hb.not_isOrtho_basis_self_of_separatingLeft Q.nondegenerate.1 k
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-Q.B (b i) (b i) / Q.B (b k) (b k))
    (by decide : 0 < 2)
  have aux (t : ℂ) (ht : t^2 = c^2) :
      elementary Q (b i + t • b k) (b j) ∈ short Q := by
    apply cube
    · have hs := (eq_div_iff hk).mp (ht.trans hc)
      have hu : Q.B (b k) (b i) = 0 := hb hki
      have hv : Q.B (b i) (b k) = 0 := hb hki.symm
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hu,hv]
      linear_combination hs
    · have hu : Q.B (b i) (b j) = 0 := hb hij
      have hv : Q.B (b k) (b j) = 0 := hb hkj
      simp [hu,hv]
  let U := Submodule.span ℂ (short Q)
  apply (U.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp
  have he : (2:ℂ) • elementary Q (b i) (b j) =
      elementary Q (b i + c • b k) (b j) + elementary Q (b i + (-c) • b k) (b j) := by
    change (2:ℂ) • tensor Q (b i) (b j) =
      tensor Q (b i + c • b k) (b j) + tensor Q (b i + (-c) • b k) (b j)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,two_smul]
    rw [neg_smul]
    abel
  rw [he]
  exact U.add_mem (Submodule.subset_span (aux c rfl))
    (Submodule.subset_span (aux (-c) (neg_sq c)))

variable [FiniteDimensional ℂ V]

theorem orthogonal (h : Q.ε = 1) : Submodule.span ℂ (short Q) = ⊤ := by
  have hs : LinearMap.IsSymm Q.B := ⟨fun x y ↦ by
    change Q.B x y = Q.B y x
    rw [Q.B_swap y x,h,one_mul]⟩
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  apply basis_test b
  intro i j
  by_cases hij : i = j
  · rw [hij,self_zero h]
    exact Submodule.zero_mem _
  by_cases hp : ∀ k, k = i ∨ k = j
  · exact Submodule.subset_span (show elementary Q (b i) (b j) ∈ short Q from
      Or.inr (central b h hp))
  push Not at hp
  obtain ⟨k,hi,hj⟩ := hp
  exact with_third b hb hij hi hj

theorem finite_generators (Q : ClassicalSpace V) :
    ∃ (r : ℕ) (f : Fin r → matrixLie Q), (∀ i, f i ∈ short Q) ∧
      Submodule.span ℂ (Set.range f) = ⊤ := by
  have hs : Submodule.span ℂ (short Q) = ⊤ :=
    Q.ε_cases.elim orthogonal alternating
  obtain ⟨f,hf,he,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (short Q)
  exact ⟨_,f,hf,he.trans hs⟩

end BMSZ.AC.Growth
