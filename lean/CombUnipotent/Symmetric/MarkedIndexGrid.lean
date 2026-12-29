import CombUnipotent.Symmetric.MarkedLatticeAction

/-! # Integral labels for the actual complex Cartan coset -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan
attribute [local instance 100] LieRing.ofAssociativeRing

theorem unique_coset_label {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : Basis (Fin n) ℂ V) (a : S n) (w : Fin n → ℤ)
    (y : (flag B a).Weight) (hy : y ∈ (lattice B a).coset (halfWeight B a w)) :
    ∃! ν : Fin n → ℤ, halfWeight B a w + integralWeight B a ν = y := by
  rcases hy with ⟨q, hq⟩
  obtain ⟨ν, rfl⟩ := (latticeEquiv B a).surjective q
  refine ⟨ν, ?_, ?_⟩
  · exact hq
  · intro μ hμ
    have hsum : halfWeight B a w + integralWeight B a μ =
        halfWeight B a w + integralWeight B a ν := hμ.trans hq.symm
    exact integralWeight_injective B a (add_left_cancel hsum)

theorem rebase_coset {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : Basis (Fin n) ℂ V) (a : S n) (w : Fin n → ℤ) (b : Fin n → ℤ) :
    (lattice B a).coset (halfWeight B a (translateWeight w b)) = (lattice B a).coset (halfWeight B a w) := by
  rw [halfWeight_translate B a w b]
  apply Set.ext
  intro y
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨latticeEquiv B a b + q, ?_⟩
    change halfWeight B a w + (integralWeight B a b + q.val) =
      halfWeight B a w + integralWeight B a b + q.val
    exact (add_assoc _ _ _).symm
  · rintro ⟨q, rfl⟩
    refine ⟨q - latticeEquiv B a b, ?_⟩
    change halfWeight B a w + integralWeight B a b +
        (q.val - integralWeight B a b) = halfWeight B a w + q.val
    abel

theorem label_functional {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : Basis (Fin n) ℂ V) (a : S n) (w : Fin n → ℤ) (ν : Fin n → ℤ) :
    halfWeight B a w + integralWeight B a ν = xiDual B a (abstractWeight (fun i ↦ (w i : ℂ) / 2 + (ν i : ℂ))) := by
  rw [← numberedWeight_eq]
  unfold halfWeight
  rw [integralWeight_apply B a ν]
  exact (map_add (numberedWeight B a) (fun i ↦ (w i : ℂ) / 2) (fun i ↦ (ν i : ℂ))).symm

theorem rebase_value {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : Basis (Fin n) ℂ V) (a : S n) (w : Fin n → ℤ) (b ν : Fin n → ℤ) :
    halfWeight B a (translateWeight w b) + integralWeight B a ν = halfWeight B a w + integralWeight B a (b + ν) := by rw [halfWeight_translate, map_add, add_assoc]

theorem coset_add_mem {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : Basis (Fin n) ℂ V) (a : S n) (w : Fin n → ℤ) (z : (flag B a).Weight)
    (hz : z ∈ (lattice B a).coset (halfWeight B a w)) (b : (lattice B a).Q) :
    z + b.val ∈ (lattice B a).coset (halfWeight B a w) := by
  rcases hz with ⟨q, rfl⟩
  exact ⟨q + b, (add_assoc _ _ _).symm⟩

theorem label_weyl {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : Basis (Fin n) ℂ V) (a : S n) (w : Fin n → ℤ) (g : parityGroup w) (ν : Fin n → ℤ) :
    (weylEquiv B a g.val).val (halfWeight B a w + integralWeight B a ν) = halfWeight B a w + integralWeight B a (affineShift w g.val + arrange g.val.symm ν) := by
  rw [map_add, weyl_halfWeight B a g.val w, weyl_integralWeight B a g.val ν]
  have h := (halfWeight_sub B a (arrange g.val.symm w) w (affineShift w g.val)).mpr (affineShift_spec w g)
  have h' := sub_eq_iff_eq_add.mp h
  rw [map_add, h']
  abel

theorem label_injective {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : Basis (Fin n) ℂ V) (a : S n) (w : Fin n → ℤ) :
    Function.Injective (fun ν : Fin n → ℤ ↦ halfWeight B a w + integralWeight B a ν) := by
  intro ν μ h
  exact integralWeight_injective B a (add_left_cancel h)

theorem index_tensor_iff {A L Q Y : Type*} [Add A] (j : A ≃ L) (q : A ≃ Q) (step : L → Q → L)
    (hstep : ∀ ν β, step (j ν) (q β) = j (ν + β)) (T : Q → Y → Y → Prop) (Γ : L → Y) :
    (∀ z b, T b (Γ z) (Γ (step z b))) ↔ ∀ ν β, T (q β) (Γ (j ν)) (Γ (j (ν + β))) := by
  constructor
  · intro h ν β
    simpa only [hstep] using h (j ν) (q β)
  · intro h z b
    obtain ⟨ν, rfl⟩ := j.surjective z
    obtain ⟨β, rfl⟩ := q.surjective b
    rw [hstep]
    exact h ν β

theorem index_condition_iff {A L Y : Type*} (j : A ≃ L) (D : L → Y → Prop) (Γ : L → Y) :
    (∀ z, D z (Γ z)) ↔ ∀ ν, D (j ν) (Γ (j ν)) := by
  constructor
  · intro h ν
    exact h (j ν)
  · intro h z
    obtain ⟨ν, rfl⟩ := j.surjective z
    exact h ν

end BMSZ.Counting.Symmetric.Marked.Cartan
