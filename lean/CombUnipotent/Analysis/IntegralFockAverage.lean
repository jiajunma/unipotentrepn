import CombUnipotent.Analysis.IntegralFockFinite

/-! # Compact averaging on algebraic spaces of locally finite vectors -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open MeasureTheory Module
open scoped Classical

variable {K X Y Z : Type*} [TopologicalSpace K] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

def FiniteMap (f : K → X) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → X) (a : ι → K → ℂ),
    (∀ i, Continuous (a i)) ∧ ∀ k, f k = ∑ i, a i k • v i

theorem dual_ext {x y : X} (h : ∀ L : Dual ℂ X, L x = L y) : x = y := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  exact fun L ↦ by rw [map_sub,h,sub_self]

namespace FiniteMap

variable {f g : K → X} {h : K → Y}

theorem add (hf : FiniteMap f) (hg : FiniteMap g) : FiniteMap (fun k ↦ f k + g k) := by
  obtain ⟨ι,_,v,a,ha,he⟩ := hf
  obtain ⟨κ,_,w,b,hb,hg⟩ := hg
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim v w,Sum.elim a b,?_,?_⟩
  · rintro (i|i)
    · exact ha i
    exact hb i
  intro k
  dsimp only
  rw [he,hg,Fintype.sum_sum_type]
  rfl

theorem bilinear (hf : FiniteMap f) (hh : FiniteMap h) (T : X →ₗ[ℂ] Y →ₗ[ℂ] Z) :
    FiniteMap (fun k ↦ T (f k) (h k)) := by
  obtain ⟨ι,_,v,a,ha,he⟩ := hf
  obtain ⟨κ,_,w,b,hb,hg⟩ := hh
  refine ⟨ι × κ,inferInstance,fun i ↦ T (v i.1) (w i.2),fun i k ↦ a i.1 k * b i.2 k,
    fun i ↦ (ha _).mul (hb _),fun k ↦ ?_⟩
  simp only [he,hg,Fintype.sum_prod_type,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem scalar (hf : FiniteMap f) (L : Dual ℂ X) : Continuous fun k ↦ L (f k) := by
  obtain ⟨ι,_,v,a,ha,he⟩ := hf
  simp only [he,map_sum,map_smul,smul_eq_mul]
  exact continuous_finsetSum _ fun i _ ↦ (ha i).mul continuous_const

theorem of_finite (S : Submodule ℂ X) [FiniteDimensional ℂ S] (hs : ∀ k, f k ∈ S)
    (hc : ∀ L : Dual ℂ X, Continuous fun k ↦ L (f k)) : FiniteMap f := by
  let b := finBasis ℂ S
  choose L hL using fun i ↦ (b.coord i).exists_extend (p := S)
  refine ⟨Fin (finrank ℂ S),inferInstance,fun i ↦ (b i).val,fun i k ↦ L i (f k),fun i ↦ hc _,?_⟩
  intro k
  let x : S := ⟨f k,hs k⟩
  have he (i) : L i (f k) = b.repr x i := DFunLike.congr_fun (hL i) x
  rw [show f k = S.subtype x from rfl] at he
  change S.subtype x = ∑ i, L i (S.subtype x) • S.subtype (b i)
  simp only [he,← S.subtype.map_smul,← map_sum,b.sum_repr]

variable [MeasurableSpace K] [OpensMeasurableSpace K] [CompactSpace K]
  (dk : Measure K) [IsFiniteMeasure dk]

theorem exists_integral (hf : FiniteMap f) :
    ∃ x : X, ∀ L : Dual ℂ X, L x = ∫ k, L (f k) ∂dk := by
  obtain ⟨ι,_,v,a,ha,he⟩ := hf
  refine ⟨∑ i, (∫ k, a i k ∂dk) • v i,fun L ↦ ?_⟩
  simp only [he,map_sum,map_smul,smul_eq_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const]
  intro i _
  exact ((ha i).mul continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end FiniteMap

variable [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  (dk : Measure K) [IsProbabilityMeasure dk] {τ : K → Module.End ℂ X}
  (ht : ∀ x, FiniteMap fun k ↦ τ k x)

def mean (ht : ∀ x, FiniteMap fun k ↦ τ k x) : Module.End ℂ X where
  toFun x := (FiniteMap.exists_integral dk (ht x)).choose
  map_add' x y := by
    apply dual_ext
    intro L
    rw [map_add,(FiniteMap.exists_integral dk (ht _)).choose_spec,
      (FiniteMap.exists_integral dk (ht x)).choose_spec,
      (FiniteMap.exists_integral dk (ht y)).choose_spec]
    simp only [map_add]
    exact integral_add (((ht x).scalar L).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (((ht y).scalar L).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  map_smul' c x := by
    apply dual_ext
    intro L
    rw [map_smul,(FiniteMap.exists_integral dk (ht _)).choose_spec,
      (FiniteMap.exists_integral dk (ht x)).choose_spec]
    simp only [map_smul,RingHom.id_apply,integral_smul]

theorem mean_formula (x : X) (L : Dual ℂ X) :
    L (mean dk ht x) = ∫ k, L (τ k x) ∂dk := (FiniteMap.exists_integral dk (ht x)).choose_spec _

theorem mean_fixed (x : X) (h : ∀ k, τ k x = x) : mean dk ht x = x := by
  apply dual_ext
  intro L
  simp only [mean_formula,h,integral_const,probReal_univ,one_smul]

theorem mean_mem (x : X) (S : Submodule ℂ X) (hs : ∀ k, τ k x ∈ S) : mean dk ht x ∈ S := by
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply dual_ext
  intro L
  change (L.comp S.mkQ) (mean dk ht x) = _
  have h (k) : (L.comp S.mkQ) (τ k x) = 0 := by
    rw [LinearMap.comp_apply,show S.mkQ (τ k x) = 0 from
      (Submodule.Quotient.mk_eq_zero S).mpr (hs k),map_zero]
  rw [mean_formula]
  simp [h]

theorem mean_invariant [Group K] [MeasurableMul K] [dk.IsMulLeftInvariant]
    (hm : ∀ k l x, τ (k*l) x = τ k (τ l x)) (x : X) (g : K) :
    τ g (mean dk ht x) = mean dk ht x := by
  apply dual_ext
  intro L
  change (L.comp (τ g)) (mean dk ht x) = _
  rw [mean_formula,mean_formula,← integral_mul_left_eq_self (fun k ↦ L (τ k x)) g]
  simp only [LinearMap.comp_apply,hm]

theorem mean_map (S : X →ₗ[ℂ] Y) {σ : K → Module.End ℂ Y}
    (hs : ∀ x, FiniteMap fun k ↦ σ k x) (x : X) (h : ∀ k, S (τ k x) = σ k (S x)) :
    S (mean dk ht x) = mean dk hs (S x) := by
  apply dual_ext
  intro L
  change (L.comp S) (mean dk ht x) = _
  rw [mean_formula,mean_formula]
  simp only [LinearMap.comp_apply,h]

end BMSZ.Analysis.SectionTen.Moment.Fock
