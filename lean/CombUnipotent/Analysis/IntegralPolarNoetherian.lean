import CombUnipotent.Analysis.IntegralPolarVariables

/-! # Finite coordinate actions for the associated graded space and a theta module -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module MvPolynomial
open scoped Classical TensorProduct

variable {V M κ : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module (Poly V) M] [Fintype κ]

theorem noetherian_of_expansions [Module.Finite (Poly V) M]
    [Module ℂ M] [IsScalarTower ℂ (Poly V) M] (a : κ → Coordinate V)
    (h : ∀ i : Coordinate V, ∃ r : κ → ℂ,
      ∀ x : M, (X i : Poly V) • x = ∑ j, r j • ((X (a j) : Poly V) • x)) :
    IsNoetherian (Poly V) M := by
  apply noetherian_of_symbols a
  intro i
  obtain ⟨r,hr⟩ := h i
  refine ⟨∑ j, C (r j) * X j,fun m ↦ ?_⟩
  rw [map_sum,Finset.sum_smul,hr]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_mul,rename_C,rename_X,mul_smul,← algebraMap_eq,
      IsScalarTower.algebraMap_smul]

variable {Y I L K : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [Fintype I] [Group L] [Group K] {P : Paths V L I} {j : K →* L}
  {r : L → Y →L[ℂ] Y} {F : Layers V Y}

theorem graded_noetherian (h : Layers.Good P j r F) : IsNoetherian (Poly V) F.Gr := by
  have := h.good
  obtain ⟨n,a,ha⟩ := finite_selection P.coeff
  obtain ⟨A,hA⟩ := h.differential
  apply noetherian_of_expansions a
  intro i
  obtain ⟨p,hp⟩ := ha i
  have he : F.act i = ∑ b, p b • F.act (a b) := by
    simp only [← hA,Differential.act,← hp,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum,
      Finset.sum_smul,smul_eq_mul,smul_smul]
    rw [Finset.sum_comm]
  refine ⟨p,fun x ↦ ?_⟩
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  have hz : F.shift i z = ∑ b, p b • F.shift (a b) z := by
    apply Subtype.ext
    apply _root_.funext
    rintro (_|k)
    · simp [Layers.shift]
    simp only [Layers.shift,LinearMap.coe_mk,AddHom.coe_mk,Layers.move,
      Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,he,
      LinearMap.sum_apply,LinearMap.smul_apply]
  simp only [Layers.X_smul,Layers.symbol_mk,hz,map_sum,map_smul]

variable {W G H : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [Algebra (Poly V) (MvPolynomial κ ℂ)] [Algebra (Poly W) (MvPolynomial κ ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial κ ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial κ ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial κ ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial κ ℂ)]
  {α : (κ → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (κ → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → MvPolynomial κ ℂ → MvPolynomial κ ℂ} {v : G → M →+ M}

open TensorProduct

omit [IsScalarTower ℂ (Poly V) (MvPolynomial κ ℂ)] in
theorem theta_noetherian [Module.Finite (Poly W) (Theta (Poly V) (Poly W) a v)]
    (hβ : algebraMap (Poly W) (MvPolynomial κ ℂ) = pullback β α) :
    IsNoetherian (Poly W) (Theta (Poly V) (Poly W) a v) := by
  obtain ⟨n,w,hw⟩ := finite_selection (V := W) id
  apply noetherian_of_expansions w
  intro i
  obtain ⟨p,hp⟩ := hw i
  change ∑ j, p j • w j = i at hp
  have he : algebraMap (Poly W) (MvPolynomial κ ℂ) (X i) =
      ∑ j, p j • algebraMap (Poly W) (MvPolynomial κ ℂ) (X (w j)) := by
    rw [hβ]
    apply MvPolynomial.funext
    intro z
    simp only [← aeval_eq_eval,map_sum,map_smul,pullback_eval,ev,eval_X]
    rw [← hp,LinearMap.sum_apply]
    simp
  refine ⟨p,fun q ↦ ?_⟩
  obtain ⟨z,rfl⟩ := (diagonal (Poly V) (Poly W) a v).mkQ_surjective q
  rw [← map_smul]
  simp only [← map_smul,← LinearMap.map_smul_of_tower,← map_sum]
  apply congrArg
  induction z using TensorProduct.inductionOn with
  | add _ _ hi hj => simp only [smul_add,hi,hj,Finset.sum_add_distrib]
  | tmul u y =>
    simp only [smul_tmul',Algebra.smul_def,he,Finset.sum_mul,sum_tmul]
    simp [mul_assoc]

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
