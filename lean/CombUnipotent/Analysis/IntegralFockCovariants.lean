import CombUnipotent.Analysis.IntegralFockNullMean

/-! # Finite-dimensional covariants over a thickened null cone -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V G : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}

variable {M K : Type*} [AddCommGroup M] [Module ℂ M] [Module (Poly V) M]
  [IsScalarTower ℂ (Poly V) M] {j : K → G} {U : Submodule ℂ M}

/-- Polynomial relations amongst covariants of the same type can be
translated coefficient by coefficient. -/
def Translatable (s : Cover G Q) (j : K → G) (U : Submodule ℂ M) : Prop :=
  ∀ (B : Finset M), (∀ b : B, b.val ∈ U) → ∀ (p : B → Poly V) (x : M),
    x ∈ U → (∑ b, p b • b.val) = x →
      ∀ k : K, (∑ b, translates s (p b) (j k) • b.val) = x

variable (hj : ∀ k ∈ Q.compactGroup, ∃ g, s.rep (j g) = k)
  (h : Translatable s j U)

include hj h in
theorem average_step {B : Finset M} {n : ℕ} (hB : ∀ b : B, b.val ∈ U)
    (hI : ∀ b : B, b.val ∈ power M (Polarized.output Q xs) n)
    {p : B → Poly V} {x : M} (hx : x ∈ U) (he : (∑ b, p b • b.val) = x) :
    x - ∑ b, ev 0 (p b) • b.val ∈ power M (Polarized.output Q xs) (n+1) := by
  let I := Polarized.output Q xs
  let Y := (power M I (n+1)).restrictScalars ℂ
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff Y _).mp
  intro φ hφ
  obtain ⟨r,hr,ht⟩ := null_reynolds s xs
  let L (b : B) : Dual ℂ (Poly V) := φ.comp (LinearMap.id.smulRight b.val)
  have hb (b) := ht (p b) (L b) (fun q hq ↦ by
    apply (Y.mem_dualAnnihilator _).mp hφ (q • b.val)
    change q • b.val ∈ power M I (n+1)
    rw [power_succ]
    exact Submodule.smul_mem_smul hq (hI b))
  let f (b : B) (g : G) := L b (translates s (p b) g)
  have he' (g) : (∑ b, f b) g = φ x := by
    have hm : MatrixMap s (∑ b, f b) := by
      rw [show (∑ b, f b) = (fun t ↦ ∑ b, f b t) from funext fun _ ↦ Finset.sum_apply _ _ _]
      exact MatrixMap.sum _ (fun b ↦ (hb b).1)
    refine compact_constant j hj hm (fun k ↦ ?_) g
    rw [Finset.sum_apply]
    exact (map_sum φ _ _).symm.trans (congrArg φ (h B hB p x hx he k))
  have hr' := congrArg r (funext he')
  rw [map_sum,hr] at hr'
  rw [map_sub,sub_eq_zero,← hr',map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine (hb b).2.trans ?_
  change φ ((C (ev 0 (p b)) : Poly V) • b.val) = _
  rw [← algebraMap_eq,IsScalarTower.algebraMap_smul]

variable [IsNoetherian (Poly V) M]

include hj h in
theorem finite {m : ℕ} (hm : power M (Polarized.output Q xs) m = ⊥) :
    FiniteDimensional ℂ U := by
  let Y n := U ⊓ (power M (Polarized.output Q xs) n).restrictScalars ℂ
  have hv (n : ℕ) (hn : n ≤ m) : FiniteDimensional ℂ (Y n) := by
    induction hn using Nat.decreasingInduction with
    | self =>
      have : Y m = ⊥ := by simp [Y,hm]
      rw [this]; infer_instance
    | of_succ n _ ih =>
      obtain ⟨B,hB,hb⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
        (R := Poly V) (Y n : Set M)).mp (IsNoetherian.noetherian _)
      apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (B : Set M) ⊔ Y (n+1))
      intro x hx
      have he : x ∈ Submodule.span (Poly V) (Set.range fun b : B ↦ b.val) := by
        rw [show Set.range (fun b : B ↦ b.val) = (B : Set M) from Subtype.range_coe,← hb]
        exact Submodule.subset_span hx
      obtain ⟨p,hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp he
      let v := ∑ b, ev 0 (p b) • b.val
      have h₁ : v ∈ Submodule.span ℂ (B : Set M) := Submodule.sum_mem _ fun b _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span b.prop)
      have h₂ : v ∈ U := Submodule.sum_mem _ fun b _ ↦
        Submodule.smul_mem _ _ (hB b.prop).1
      have h₃ := average_step hj h (B := B) (n := n) (xs := xs)
        (fun b ↦ (hB b.prop).1) (fun b ↦ (hB b.prop).2) hx.1 hp
      exact Submodule.mem_sup.mpr ⟨v,h₁,x-v,⟨U.sub_mem hx.1 h₂,h₃⟩,add_sub_cancel _ _⟩
  have he : Y 0 = U := by simp [Y,power_zero]
  rw [← he]
  exact hv 0 (Nat.zero_le _)

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
