import CombUnipotent.Analysis.SphericalRootsDense

/-! # Identification of the compact stabilizer from density -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory Matrix Filter Topology

variable {R : Signature} {n z : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {B K M L : Subgroup G} [LocallyCompactSpace B] [CompactSpace K] [CompactSpace M]
  {C : Triangular.Chart B (w o)} {D : ANCoordinates B K} {O : Opposite C K M L}

theorem Preserves.mul {X Y : Full n z} (hx : Preserves X) (hy : Preserves Y) :
    Preserves (X*Y) := by
  intro i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [hx i,hy _ j,mul_zero,zero_mul,Finset.sum_const_zero,zero_add]

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [CompactSpace K] [CompactSpace M] [LocallyCompactSpace B] in
theorem Opposite.bounded (O : Opposite C K M L) (l : L)
    {U : Set L} (hu : IsCompact U) (h : ∀ s, O.dilation s l ∈ U) : (l : G) ∈ M := by
  obtain ⟨⟨m,x⟩,rfl⟩ := O.split.surjective l
  obtain ⟨v,hv,he⟩ := O.reverse
  have hd (s : ℝ) : O.dilation s (O.split (m,x)) =
      O.split (m,dilate (w o (s • v)) x) := by
    have h₁ := congrArg Inv.inv (he s)
    rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv] at h₁
    have h₂ : (axis C (s • v))⁻¹ * (C.split (0,x) : G) * axis C (s • v) =
        (C.split (0,dilate (w o (s • v)) x) : G) := congrArg Subtype.val (C.conjugate _ _ _)
    have hz : ray C s * O.element x * (ray C s)⁻¹ = O.element (dilate (w o (s • v)) x) := by
      simp only [Opposite.element,opposite]
      rw [← mul_assoc,← mul_assoc,he,mul_assoc _ (O.longest : G)⁻¹,h₁,← h₂]
      simp only [mul_assoc]
    apply Subtype.ext
    rw [show O.dilation s (O.split (m,x)) = O.transport s _ from rfl,
      O.transport_val,O.read,O.read,← Opposite.element,← Opposite.element,← hz,
      ← mul_assoc,O.central,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv]
    simp only [mul_assoc]
  have hx : x = 0 := by
    ext i
    by_contra! hi
    have hc : Continuous (fun u : L ↦ |(O.split.symm u).2 i|) :=
      ((continuous_apply i).comp O.split.symm.continuous.snd).abs
    obtain ⟨c,hc⟩ := (hu.image hc).bddAbove
    have hs := (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (hv i))).atTop_mul_const
      (abs_pos.mpr hi)
    obtain ⟨s,hs⟩ := (hs.eventually (eventually_gt_atTop c)).exists
    have ha : |(O.split.symm (O.dilation (-s) (O.split (m,x)))).2 i| ≤ c :=
      hc ⟨_,h (-s),rfl⟩
    simp only [hd,O.split.symm_apply_apply,dilate,w_smul,neg_mul,neg_neg,abs_mul,
      abs_of_pos (Real.exp_pos _)] at ha
    exact hs.not_ge ha
  rw [hx,← Opposite.into,O.into_val]
  exact m.property

omit [CompactSpace K] [CompactSpace M] in
theorem Opposite.fixed_density (O : Opposite C K M L) (A : Model C K z)
    (D : ANCoordinates B K) (l : L) (h : Preserves (A.rep l)) : density D l = 1 := by
  obtain ⟨k,hk⟩ := O.limit l⁻¹
  simp only [Subgroup.coe_inv,inv_inv] at hk
  have hm := A.opposite_det hk
  have hu := VolumeFrame.ortho _ A.adjoint.unit
  have he := A.adjoint.energy_left D (l : G)⁻¹
  change VolumeFrame.energy (A.rep (l : G)⁻¹⁻¹ * frame n z) = _ at he
  rw [inv_inv,h.stable,VolumeFrame.change,hm,one_pow,one_mul] at he
  have hd : |(A.adjoint.block (D.β (l : G)⁻¹)⁻¹).det| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    apply mul_right_cancel₀ hu.ne'
    rw [one_pow,one_mul]
    exact he.symm
  have hh := A.adjoint.reciprocal D (l : G)⁻¹
  rw [hd,one_mul] at hh
  exact hh

theorem Expression.in_compact (E : Expression D O) (A : Model C K z)
    (l : L) (h : Preserves (A.rep l)) : (l : G) ∈ M := by
  refine O.bounded l (E.compact (show (0 : ℝ) < 1 from one_pos)) fun s ↦ ?_
  refine le_of_eq (O.fixed_density A D _ ?_).symm
  rw [show O.dilation s l = O.transport s _ from rfl,O.transport_val,map_mul,map_mul]
  exact ((A.positive_block (C.axis (s • height R))).mul h).mul
    (A.positive_block (C.axis (s • height R))⁻¹)

namespace Coordinates
variable (P : Coordinates R B K M L n z)

theorem stabilizer_of_dense (hd : Dense (cell B L)) : P.Stabilizer := by
  intro k hk
  have ht : P.matrix.test (k : G)⁻¹ ≠ 0 := by
    rw [Model.test,inv_inv]
    have h := compact_det (P.matrix.compact k) hk
    intro he
    simp [he] at h
  obtain ⟨b,l,hl⟩ := (cell_iff B L _).mp ((P.dense_test hd _).mpr ht)
  have he : (k : G) * b = l := by
    rw [← mul_inv_eq_one]
    rw [mul_assoc,hl,mul_inv_cancel]
  have hm : (l : G) ∈ M := by
    apply P.expression.in_compact P.matrix l
    rw [← he,map_mul]
    exact hk.mul (P.matrix.positive_block b)
  have hlo : (l : G) ∈ K := P.opposite.compact hm
  have h₁ : P.D.β (((k : G)⁻¹) * (1 : G)) = (1 : B) := by
    simpa using P.D.read_β 1 k⁻¹
  rw [mul_one,← hl] at h₁
  have hb : b = 1 := (P.D.read_β b (⟨l,hlo⟩ : K)⁻¹).symm.trans h₁
  rw [hb,Subgroup.coe_one,mul_one] at he
  rw [he]
  exact hm

end Coordinates
end BMSZ.Analysis.Positive.ClassicalRoots
