import CombUnipotent.Analysis.HeisenbergWeylDecay

/-!
# Reconstruction of the inverse on the full Fréchet space

The coefficient of the normalized Gaussian decays rapidly on every
vector in the ambient space. Integration against the corresponding
packets gives a continuous left inverse, which is a right inverse by
density.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Weyl
open Heisenberg.Fourier Kernel MeasureTheory Filter OpenCell.Frechet
open OpenCell.Kernel (wt wt_one wt_pos)
open scoped SchwartzMap NNReal InnerProductSpace

variable {l : ℕ}

theorem amplitude_eq (u : Model l) (x : Plane l) :
    pairing u (rho (displacement x) (Vacuum.vector l)) =
      amplitude (gaussian l) (lift l u) x := by
  rw [pairing,← change_measure (fun t ↦ u t * star (rho (displacement x) (Vacuum.vector l) t))]
  rw [amplitude,← SchwartzMap.fourier_coe,Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change lift l u y * star (lift l (rho (displacement x) (Vacuum.vector l)) y) = _
  have he (z : E l) : star (lift l (Vacuum.vector l) z) = lift l (Vacuum.vector l) z := by
    change star (Vacuum.vector l (forget l z)) = Vacuum.vector l (forget l z)
    rw [Vacuum.vector_apply,← starRingEnd_apply,Complex.conj_ofReal]
  have hχ : star (OpenCell.Kernel.phase x.2 y) =
      (Real.fourierChar (-⟪y,x.2⟫_ℝ) : ℂ) := by
    rw [OpenCell.Kernel.phase,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj,real_inner_comm y]
    rfl
  dsimp only
  rw [displacement_apply,packet_apply,star_mul,hχ,he,window_apply,Circle.smul_def,smul_eq_mul]
  unfold gaussian
  ring

attribute [local instance] Kernel.schwartz_poly

namespace Comparison
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [IsUniformAddGroup F] [PolynormableSpace ℂ F] [FirstCountableTopology F]
  [CompleteSpace F] [T2Space F] {P : Point l →* (F ≃L[ℂ] F)} (R : Comparison P)

def integrand (u : F) (x : Plane l) :=
  R.coefficient (Vacuum.vector l) x u • packet (gaussian l) x

theorem inverse_bound (p : Seminorm ℂ 𝓢(E l,ℂ)) (hp : Continuous p) :
    ∃ (q : Seminorm ℂ F) (b : Plane l → ℝ), Continuous q ∧ Integrable b ∧
      (∀ x, 0 ≤ b x) ∧ ∀ u x, p (R.integrand u x) ≤ q u * b x := by
  obtain ⟨k,C,hC,hk⟩ := (packet_poly (gaussian l)).bound p hp
  let m := (volume : Measure (Plane l)).integrablePower
  obtain ⟨q,hq,he⟩ := R.rapid_seminorm (k+m) (Vacuum.vector l)
  have : (volume : Measure (Plane l)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod];constructor
  have hi := OpenCell.Induction.Packing.integrable_power (volume : Measure (Plane l))
  refine ⟨q,_,hq,hi.const_mul C,fun x ↦ mul_nonneg hC
    (inv_nonneg.mpr (pow_nonneg (wt_pos _).le _)),fun u x ↦ ?_⟩
  rw [integrand,map_smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (hk x) (norm_nonneg _)).trans ?_
  rw [← mul_assoc (q u),← div_eq_mul_inv,le_div_iff₀ (pow_pos (wt_pos x) m)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he x u) hC)
  rw [pow_add]
  exact le_of_eq (by ring)

theorem inverse_summable (u : F) : SummableIn volume (R.integrand u) := by
  have : (uniformity 𝓢(E l,ℂ)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace 𝓢(E l,ℂ) := UniformSpace.pseudoMetricSpace _
  have hc := (R.coefficient_cont (Vacuum.vector l) u).smul (packet_poly (gaussian l)).continuous
  apply SummableIn.of_bound hc.stronglyMeasurable
  intro p hp
  obtain ⟨q,b,_,hi,_,he⟩ := R.inverse_bound p hp
  exact ⟨_,hi.const_mul (q u),he u⟩

private def inverseLinear : F →ₗ[ℂ] 𝓢(E l,ℂ) where
  toFun u := (R.inverse_summable u).integral
  map_add' u v := by
    refine dual_ext fun L ↦ ?_
    rw [map_add,((R.inverse_summable _).represents L).2,
      ((R.inverse_summable _).represents L).2,((R.inverse_summable _).represents L).2,
      ← integral_add ((R.inverse_summable u).represents L).1
        ((R.inverse_summable v).represents L).1]
    simp only [integrand,map_add,add_smul]
  map_smul' c u := by
    refine dual_ext fun L ↦ ?_
    rw [map_smul,((R.inverse_summable _).represents L).2,
      ((R.inverse_summable _).represents L).2,← integral_smul]
    simp only [integrand,map_smul,RingHom.id_apply,smul_eq_mul,mul_assoc]

def inverseSchwartz : F →L[ℂ] 𝓢(E l,ℂ) where
  toLinearMap := R.inverseLinear
  cont := by
    apply (PolynormableSpace.withSeminorms ℂ 𝓢(E l,ℂ)).continuous_of_continuous_comp
    intro p
    obtain ⟨q,b,hq,hi,hb,he⟩ := R.inverse_bound p.val p.property
    let c : ℝ≥0 := ⟨∫ z, b z,integral_nonneg hb⟩
    refine Seminorm.continuous_of_le (q := c • q) (continuous_const.mul hq) fun u ↦ ?_
    apply ((R.inverse_summable u).integral_le p.property).trans
    refine (integral_mono ((R.inverse_summable u).bound p.val p.property)
      (hi.const_mul (q u)) (he u)).trans_eq ?_
    rw [integral_const_mul,mul_comm]
    rfl

def inverse : F →L[ℂ] Model l := (lift l).symm.toContinuousLinearMap.comp R.inverseSchwartz

theorem inverse_image (u : Model l) : R.inverse (R.T u) = u := by
  have he : R.inverseSchwartz (R.T u) = lift l u := by
    refine dual_ext fun L ↦ ?_
    have ht := ((R.inverse_summable (R.T u)).represents L).2
    refine ht.trans ?_
    rw [recover_linear (gaussian l) (lift l u) (gaussian_unit l) L]
    simp only [integrand,R.coefficient_image,amplitude_eq,map_smul,smul_eq_mul]
  change (lift l).symm (R.inverseSchwartz (R.T u)) = u
  rw [he,ContinuousLinearEquiv.symm_apply_apply]

theorem image_inverse (v : F) : R.T (R.inverse v) = v := by
  refine R.dense.induction_on v ?_ ?_
  · exact isClosed_eq (R.T.continuous.comp R.inverse.continuous) continuous_id
  intro u
  rw [R.inverse_image]

def equiv : Model l ≃L[ℂ] F :=
  ContinuousLinearEquiv.ofContinuousLinearMap R.T R.inverse
    (by ext1 v; exact R.image_inverse v) (by ext1 v; exact R.inverse_image v)

include R in
theorem equivalent : Equivalent P := ⟨R.equiv,R.equivariant⟩

end Comparison
end BMSZ.Analysis.Heisenberg.Weyl

namespace BMSZ.Analysis.Heisenberg

universe u

/-- Smooth Stone–von Neumann for the group law and central character
of JAMS 6.1, in every real dimension including zero. -/
theorem stone_von_neumann (l : ℕ) : StoneVonNeumann.{u} l := by
  intro F _ _ _ _ _ _ _ _ P h
  obtain ⟨R⟩ := Weyl.comparison h
  exact R.equivalent

/-- The locally convex and completeness conditions on the canonical model. -/
theorem schrodinger_frechet (l : ℕ) :
    IsUniformAddGroup (Model l) ∧ T2Space (Model l) ∧ PolynormableSpace ℂ (Model l) ∧
      FirstCountableTopology (Model l) ∧ CompleteSpace (Model l) :=
  ⟨inferInstance,inferInstance,Kernel.schwartz_poly,inferInstance,inferInstance⟩

/-- Existence, uniqueness up to topological equivalence and the full
vacuum assertion, in the smooth Fréchet category of moderate growth. -/
theorem lemma_6_1 (l : ℕ) :
    InCategory (schrodinger l) ∧ VacuumIsLine (schrodinger l) ∧
      ∀ {F : Type u} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
        [T2Space F] [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F]
        (P : Point l →* (F ≃L[ℂ] F)), InCategory P → Equivalent P ∧ VacuumIsLine P := by
  refine ⟨schrodinger_category l,schrodinger_vacuum l,?_⟩
  intro F _ _ _ _ _ _ _ _ P h
  have he := stone_von_neumann l P h
  exact ⟨he,vacuum_transport P he⟩

end BMSZ.Analysis.Heisenberg
