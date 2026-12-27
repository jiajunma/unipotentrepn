import CombUnipotent.Analysis.SphericalRootsWeyl

/-! # The canonical compact subgroup and reversal of the regular ray -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Topology Filter
open scoped Pointwise

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G]
  {B K : Subgroup G} (C : Triangular.Chart B (w o))

/-- At a split even orthogonal wall this centralizer permits the
extra reflection on the coordinate with zero height. -/
def compactPart (K : Subgroup G) : Subgroup G :=
  K ⊓ Subgroup.centralizer (Set.range (ray C))

theorem compact_iff (k : G) : k ∈ compactPart C K ↔
    k ∈ K ∧ ∀ s : ℝ, ray C s * k = k * ray C s := by
  simp only [compactPart,Subgroup.mem_inf,Subgroup.mem_centralizer_iff,Set.forall_mem_range]

instance compactSpace [IsTopologicalGroup G] [T2Space G] [CompactSpace K] :
    CompactSpace (compactPart C K) := by
  apply isCompact_iff_compactSpace.mp
  have hk : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  rw [show (compactPart C K : Set G) = (K : Set G) ∩
      ⋂ s, {k | ray C s * k = k * ray C s} by
    ext k
    simp only [SetLike.mem_coe,compact_iff,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]]
  exact hk.inter_right (isClosed_iInter fun s ↦ isClosed_eq
    (continuous_const.mul continuous_id') (continuous_id'.mul continuous_const))

variable {C}

/-- A compact representative reversing the regular ray. -/
def Reverses (C : Triangular.Chart B (w o)) (u : G) :=
  ∀ s : ℝ, ray C s * u = u * (ray C s)⁻¹

namespace Reverses
variable {u : K} (h : Reverses C u)

include h in
theorem inv : Reverses C (u : G)⁻¹ := by
  intro s
  have he := congrArg Inv.inv (h s)
  rw [mul_inv_rev,mul_inv_rev,inv_inv] at he
  exact he.symm

include h in
theorem on_compact {k : G} (hk : k ∈ compactPart C K) :
    (u : G) * k * (u : G)⁻¹ ∈ compactPart C K := by
  obtain ⟨hk,hc⟩ := (compact_iff C k).mp hk
  refine (compact_iff _ _).mpr ⟨K.mul_mem (K.mul_mem u.property hk) (K.inv_mem u.property),?_⟩
  intro s
  have he : (ray C s)⁻¹ * (u : G)⁻¹ = (u : G)⁻¹ * ray C s := by
    simpa only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel,mul_one] using
      congrArg (fun e ↦ (u : G)⁻¹ * e * (u : G)⁻¹) (h s).symm
  have hc' : (ray C s)⁻¹ * k = k * (ray C s)⁻¹ := Commute.inv_left (hc s)
  rw [← mul_assoc,← mul_assoc,h s,mul_assoc _ ((ray C s)⁻¹) k,hc',← mul_assoc,
    mul_assoc _ (ray C s)⁻¹,he]
  simp only [mul_assoc]

include h in
theorem inv_compact {k : G} (hk : k ∈ compactPart C K) :
    (u : G)⁻¹ * k * (u : G) ∈ compactPart C K := by
  simpa only [Subgroup.coe_inv,inv_inv] using (on_compact (u := u⁻¹) (inv h) hk)

end Reverses

variable [IsTopologicalGroup G] [T2Space G]

theorem normal_nilpotent (hn : compactPart C K ≤ Subgroup.normalizer (B : Set G))
    {m : G} (hm : m ∈ compactPart C K) (b : B) (hb : C.H b = 0) :
    ∃ c : B, C.H c = 0 ∧ m * b * m⁻¹ = c := by
  let c : B := ⟨m*b*m⁻¹,Subgroup.le_normalizer_iff.mp hn _ hm _ b.property⟩
  have he (s : ℝ) : (ray C s)⁻¹ * (c : G) * ray C s =
      m * ((ray C s)⁻¹ * b * ray C s) * m⁻¹ := by
    have h : Commute (ray C s) m := ((compact_iff C _).mp hm).2 s
    change (ray C s)⁻¹ * (m * b * m⁻¹) * ray C s = _
    rw [← mul_assoc,← mul_assoc,h.inv_left.eq,mul_assoc _ m⁻¹,h.inv_right.symm.eq]
    simp only [mul_assoc]
  have ha (d : B) : Tendsto (fun s ↦ (ray C s)⁻¹ * (d : G) * ray C s)
      atTop (𝓝 (C.axis (C.H d) : G)) :=
    (continuous_subtypeVal.tendsto _).comp (contract o C d)
  have ht := ((ha b).const_mul m).mul_const m⁻¹
  rw [hb,Triangular.Chart.axis,C.one,Subgroup.coe_one,mul_one,mul_inv_cancel] at ht
  have hh : C.axis (C.H c) = 1 := by
    apply Subtype.ext
    exact tendsto_nhds_unique_of_eventuallyEq (ha c) ht (Eventually.of_forall he)
  exact ⟨c,by rw [← C.H_axis (C.H c),hh,C.H_one],rfl⟩

theorem Reverses.normal {u : K} (h : Reverses C u)
    (hn : compactPart C K ≤ Subgroup.normalizer (B : Set G)) :
    compactPart C K ≤ Subgroup.normalizer (negative C u : Set G) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro m hm g hg
  obtain ⟨x,rfl⟩ := (negative_iff C _ _).mp hg
  obtain ⟨c,hc,he⟩ := normal_nilpotent hn (h.inv_compact hm) (C.split (0,x))
    (by rw [Triangular.Chart.H,C.split.symm_apply_apply])
  refine ⟨c,hc,?_⟩
  change (u : G) * (c : G) * (u : G)⁻¹ = _
  rw [← he]
  simp only [opposite,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]

def Weyl.canonical (u : K) (h : Reverses C u)
    (hn : compactPart C K ≤ Subgroup.normalizer (B : Set G)) :
    Weyl C K (compactPart C K) where
  u := u
  reverse := ⟨height R,w_pos o,h⟩
  compact := inf_le_left
  central m := ((compact_iff C _).mp m.property).2
  normal := h.normal hn

end BMSZ.Analysis.Positive.ClassicalRoots
