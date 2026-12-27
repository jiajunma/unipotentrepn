import CombUnipotent.Analysis.SphericalRootsOrbit

/-! # Unimodularity of the opposite nilradical times its compact centralizer -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory MeasureTheory.Measure Filter Topology

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]

theorem modular_auto (dh : Measure H) [dh.IsHaarMeasure] (e : H ≃ₜ* H) (g : H) :
    modularCharacter (e g) = modularCharacter g := by
  have hm : Measurable e := e.continuous.measurable
  have he : (dh.map e).map (· * e g) = (dh.map (· * g)).map e := by
    rw [Measure.map_map (measurable_mul_const (e g)) hm,
      Measure.map_map hm (measurable_mul_const g)]
    simp only [Function.comp_def,map_mul]
  change modularCharacterFun (e g) = modularCharacterFun g
  rw [modularCharacterFun_eq_haarScalarFactor (dh.map e),
    modularCharacterFun_eq_haarScalarFactor dh]
  simp only [he,haarScalarFactor_map]

namespace Opposite
variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {B K M L : Subgroup G} {C : Triangular.Chart B (w o)} (O : Opposite C K M L)

def transport (s : ℝ) (l : L) : L := (O.normalize s l).choose

omit [IsTopologicalGroup G] [T2Space G] in
theorem transport_val (s : ℝ) (l : L) :
    (O.transport s l : G) = ray C s * (l : G) * (ray C s)⁻¹ :=
  (O.normalize s l).choose_spec.symm

omit [T2Space G] in
theorem transport_cont (s : ℝ) : Continuous (O.transport s) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  simp only [Function.comp_def,O.transport_val]
  fun_prop

omit [IsTopologicalGroup G] in
theorem transport_inv (s : ℝ) (l : L) : O.transport (-s) (O.transport s l) = l := by
  have hn : ray C (-s) = (ray C s)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [ray,ray,axis,axis,← Subgroup.coe_mul,← axis_add,neg_smul,neg_add_cancel]
    exact congrArg Subtype.val C.one
  apply Subtype.ext
  rw [O.transport_val,O.transport_val,hn,inv_inv,← mul_assoc,inv_mul_cancel_left,
    mul_assoc,inv_mul_cancel,mul_one]

def dilation (s : ℝ) : L ≃ₜ* L where
  toFun := O.transport s
  invFun := O.transport (-s)
  left_inv := O.transport_inv s
  right_inv := fun l ↦ by simpa using O.transport_inv (-s) l
  map_mul' x y := Subtype.ext (by
    simp only [O.transport_val,Subgroup.coe_mul,mul_assoc,inv_mul_cancel_left])
  continuous_toFun := O.transport_cont s
  continuous_invFun := O.transport_cont (-s)

def into (m : M) : L := O.split (m,0)

omit [T2Space G] [IsTopologicalGroup G] in
theorem into_val (m : M) : (O.into m : G) = m := by
  rw [into,O.read,← element,O.zero,inv_one,mul_one]

theorem attract (m : M) (x : Coord n) :
    Tendsto (fun s ↦ O.dilation s (O.split (m,x))) atTop (𝓝 (O.into m)) := by
  apply Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  have he (s) : (O.dilation s (O.split (m,x)) : G) =
      m * (ray C s * O.element x * (ray C s)⁻¹)⁻¹ := by
    rw [show O.dilation s (O.split (m,x)) = O.transport s _ from rfl,
      O.transport_val,O.read,← element,← mul_assoc,O.central,mul_inv_rev,mul_inv_rev,inv_inv]
    simp only [mul_assoc]
  simp only [Function.comp_def,he,O.into_val]
  simpa only [inv_one,mul_one] using ((O.contracts x).inv.const_mul (m : G))

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace L] [CompactSpace M] (dl : Measure L) [dl.IsHaarMeasure]

include O dl in
theorem modular (l : L) : modularCharacter l = 1 := by
  obtain ⟨⟨m,x⟩,rfl⟩ := O.split.surjective l
  have : SecondCountableTopology L := Topology.IsInducing.subtypeVal.secondCountableTopology
  let χ := fun y : L ↦ (modularCharacter y : ℝ)
  have hc : Continuous χ := ANCoordinates.modular_continuous dl
  have h := (hc.tendsto _).comp (O.attract m x)
  have ht (s : ℝ) (j : L) : χ (O.dilation s j) = χ j := by
    unfold χ
    rw [modular_auto dl (O.dilation s)]
  simp only [Function.comp_def,ht] at h
  have hi : Continuous (fun m ↦ χ (O.into m)) := hc.comp
    (O.split.continuous.comp (continuous_id'.prodMk continuous_const))
  have hm (a b : M) : χ (O.into (a*b)) = χ (O.into a) * χ (O.into b) := by
    have he : O.into (a*b) = O.into a * O.into b :=
      Subtype.ext (by simp only [O.into_val,Subgroup.coe_mul])
    simp only [χ,he,map_mul,NNReal.coe_mul]
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hi.continuousOn
  obtain ⟨v,_,hv⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hi.continuousOn
  have hu' : χ (O.into (u*m)) ≤ χ (O.into u) := hu (Set.mem_univ _)
  have hv' : χ (O.into v) ≤ χ (O.into (v*m)) := hv (Set.mem_univ _)
  have hp (j : L) : 0 < χ j := modularCharacterFun_pos j
  rw [hm] at hu' hv'
  have h₀ : χ (O.into m) = 1 :=
    le_antisymm (le_of_mul_le_mul_left (by simpa using hu') (hp (O.into u)))
      (le_of_mul_le_mul_left (by simpa using hv') (hp (O.into v)))
  exact NNReal.coe_injective ((tendsto_nhds_unique tendsto_const_nhds h).trans h₀)

include O in
theorem right_invariant : dl.IsMulRightInvariant where
  map_mul_right_eq_self l := by
    have : SecondCountableTopology L := Topology.IsInducing.subtypeVal.secondCountableTopology
    rw [isMulLeftInvariant_eq_smul (dl.map (· * l)) dl,
      ← modularCharacterFun_eq_haarScalarFactor dl]
    change modularCharacter l • dl = dl
    rw [O.modular dl,one_smul]

end Opposite
end BMSZ.Analysis.Positive.ClassicalRoots
