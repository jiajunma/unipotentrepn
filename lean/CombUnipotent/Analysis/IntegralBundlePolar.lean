import CombUnipotent.Analysis.IntegralBundleRank
import CombUnipotent.Analysis.IntegralCycleCharacter
import CombUnipotent.Analysis.IntegralMarkResult

/-!
# Rank one and rank zero complements in the actual joint stabilizer

For a regular match the source is the direct sum of the image and the
kernel of the adjoint. A stabilizer element fixes the image pointwise.
In codimension one its full determinant reads its scalar on the complement.
This computes the two quotients for a bundle and its determinant twist.
-/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Bundle
open Module LinearMap BMSZ.Orbit
open BMSZ.Analysis.SectionTen.Moment
open OrbitFibre OrbitFibre.Polarized Characters

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C}
  {M : Type*} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}

/-- Effective descent on the source cover after the fixed character. -/
def Descended (d : Polarized.Compatible s u) (t : Cover H C) (f : V →ₗ[ℂ] W) : Prop :=
  ∀ l : s.stabilizer f, s.rep l.val = 1 → d.joint t f l = 1

/-- The map appearing in the paper, restricted to the stabilizer of the match. -/
def orientation (s : Cover G D) (f : V →ₗ[ℂ] W) : (s.stabilizer f) →* ℂ :=
  (character s 1 1).comp (s.stabilizer f).subtype

omit [FiniteDimensional ℂ V] in
theorem orientation_apply (l : s.stabilizer f) :
    orientation s f l = LinearMap.det (s.rep l.val).toLinearMap :=
  character_det s l.val

omit [FiniteDimensional ℂ W] in
theorem joint_twist (d : Polarized.Compatible s u) (t : Cover H C) (f : V →ₗ[ℂ] W)
    (χ : G →* ℂ) :
    (Cycle.multiplied d χ).joint t f =
      OrbitFibre.Bundle.twist (d.joint t f) (χ.comp (s.stabilizer f).subtype) := by
  ext l x
  obtain ⟨m,rfl⟩ := (multiple M (point (C.momentRight D f)).asIdeal).mkQ_surjective x
  rw [OrbitFibre.Bundle.twist_apply, Polarized.Compatible.joint_mk, d.joint_mk]
  change s.vacuum l.val • (multiple M (point (C.momentRight D f)).asIdeal).mkQ
    (χ l.val • u l.val m) = χ l.val • _
  rw [LinearMap.map_smul_of_tower, smul_comm]

variable (hk : ker f = ker (C.momentLeft D f))

include hk in
theorem no_complement (hz : finrank ℂ (ker (C.bilAdjoint D f)) = 0)
    (l : s.stabilizer f) : s.rep l.val = 1 := by
  have hr := C.isCompl_range_ker_bilAdjoint D f hk
  have hb := Submodule.finrank_eq_zero.mp hz
  have ht : range f = ⊤ := by simpa [hb] using hr.sup_eq_top
  ext y
  obtain ⟨x,rfl⟩ := LinearMap.range_eq_top.mp ht y
  exact l.prop x

/-- A naive step preserves the entire fibre, including higher multiplicities. -/
def naiveEquiv (hk : ker f = ker (C.momentLeft D f))
    (hz : finrank ℂ (ker (C.bilAdjoint D f)) = 0) (hc : Descended d t f) :
    Output d t f ≃ₗ[ℂ] Fibre M (C.momentRight D f) :=
  OrbitFibre.Bundle.trivialEquiv fun l ↦ hc _ (no_complement hk hz l)

include hk in
theorem determinant_action (hr : finrank ℂ (ker (C.bilAdjoint D f)) = 1)
    (t : Cover H C) (l : s.stabilizer f) (y : W) (hy : y ∈ ker (C.bilAdjoint D f)) :
    s.rep l.val y = orientation s f l • y := by
  let g := s.rep l.val
  have m := s.stabilizer_matches t l
  have hi (x : W) (hx : x ∈ range f) : g x = x := by
    obtain ⟨z,rfl⟩ := hx
    exact l.prop z
  have h₁ : ∀ x ∈ range f, g.toLinearMap x ∈ range f := m.stable_range
  have h₂ : ∀ x ∈ ker (C.bilAdjoint D f), g.toLinearMap x ∈ ker (C.bilAdjoint D f) := by
    intro x hx
    change s.rep l.val x ∈ _
    rw [mem_ker, m.adjoint, mem_ker.mp hx, map_zero]
  have h₃ : g.toLinearMap.restrict h₁ = LinearMap.id :=
    LinearMap.ext fun z ↦ Subtype.ext (hi z z.prop)
  obtain ⟨c,hc⟩ := (LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hr
    (g.toLinearMap.restrict h₂)).exists
  have he : orientation s f l = c := by
    rw [orientation_apply,
      det_eq_det_restrict_mul_of_isCompl (C.isCompl_range_ker_bilAdjoint D f hk) h₁ h₂,
      h₃, hc, det_smul, hr, pow_one, det_id, det_id, one_mul, mul_one]
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hc ⟨y,hy⟩)

include hk in
theorem orientation_kernel (hr : finrank ℂ (ker (C.bilAdjoint D f)) = 1)
    (t : Cover H C) (l : s.stabilizer f) (hl : orientation s f l = 1) :
    s.rep l.val = 1 := by
  ext y
  obtain ⟨x,z,⟨v,rfl⟩,hz,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
    (C.isCompl_range_ker_bilAdjoint D f hk).codisjoint y
  rw [map_add, l.prop, determinant_action hk hr t l z hz, hl, one_smul]
  rfl

include hk in
theorem orientation_negative (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hr : finrank ℂ (ker (C.bilAdjoint D f)) = 1) (s : Cover G D) (t : Cover H C) :
    ∃ l : s.stabilizer f, orientation s f l = -1 := by
  let A := ker (C.bilAdjoint D f)
  have hA : ∀ x ∈ A, D.S x ∈ A := by
    intro x hx
    rw [mem_ker, ← (C.mem_polarization_iff_adjoint D hd f).mp hf, mem_ker.mp hx, map_zero]
  have ho : D.B.orthogonal A = range f := by
    rw [show A = _ from ker_adjoint C D f, BilinForm.orthogonal_orthogonal D.nondegenerate
      (reflexive D)]
  have hc : IsCompl A (D.B.orthogonal A) := by
    rw [ho]
    exact (C.isCompl_range_ker_bilAdjoint D f hk).symm
  obtain ⟨g,hg⟩ := reflection_exists hA hc
  obtain ⟨i,rfl⟩ := s.onto g hg.compact
  let l : s.stabilizer f := ⟨i,fun x ↦ hg.pos (f x) (by rw [ho]; exact ⟨x,rfl⟩)⟩
  refine ⟨l,?_⟩
  obtain ⟨y,hy⟩ := finrank_pos_iff_exists_ne_zero.mp (show 0 < finrank ℂ A by rw [hr]; decide)
  have hn : y.val ≠ 0 := fun h ↦ hy (Subtype.ext h)
  apply smul_left_injective ℂ hn
  change orientation s f l • y.val = (-1 : ℂ) • y.val
  rw [← determinant_action hk hr t l y.val y.prop, neg_one_smul]
  exact hg.neg y y.prop

include hk in
/-- The full determinant on the original source realizes the twofold
quotient. The normalized kernel is allowed to act on an arbitrary fibre. -/
theorem reflects (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hr : finrank ℂ (ker (C.bilAdjoint D f)) = 1) (hc : Descended d t f) :
    OrbitFibre.Bundle.Reflects (d.joint t f) (orientation s f) := by
  refine ⟨?_, orientation_negative hk hd hf hr s t,
    fun l hl ↦ hc _ (orientation_kernel hk hr t l hl)⟩
  intro l
  rw [orientation_apply]
  exact det_form D.B D.nondegenerate (s.compact l.val).1

include hk in
/-- Dimension identity for the actual modules, with the source action on
the second module multiplied by the full determinant. -/
theorem rank_pair [FiniteDimensional ℂ (Fibre M (C.momentRight D f))]
    (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hr : finrank ℂ (ker (C.bilAdjoint D f)) = 1) (hc : Descended d t f) :
    finrank ℂ (Output d t f) + finrank ℂ (Output (Cycle.multiplied d (character s 1 1)) t f) =
      finrank ℂ (Fibre M (C.momentRight D f)) := by
  unfold Output
  rw [joint_twist]
  exact (reflects hk hd hf hr hc).rank_pair

end BMSZ.ClassicalSpace.PolarOrbit.Bundle
