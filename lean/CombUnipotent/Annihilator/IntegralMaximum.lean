import CombUnipotent.Annihilator.PairingStep
import CombUnipotent.Annihilator.CentreReduction

/-! # Strict dominance of the pairing on the integral Weyl orbit -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


variable [Fintype R.weyl] {μ ν : B.Weight}

theorem integral_maximum (hi : ν - μ ∈ R.weightGroup)
    (hr : R.RegularWeight μ) (hd : R.DominantWeight μ) (hn : R.DominantWeight ν) :
    ∀ w : R.integralGroup μ,
      R.pairing (w.val.val μ) ν ≤ R.pairing μ ν ∧
      (R.pairing (w.val.val μ) ν = R.pairing μ ν → w.val.val ν = ν) := by
  let : Fintype (R.integralGroup μ) := Fintype.ofFinite _
  let good (w : R.integralGroup μ) := R.pairing (w.val.val μ) ν ≤ R.pairing μ ν ∧
    (R.pairing (w.val.val μ) ν = R.pairing μ ν → w.val.val ν = ν)
  let S := Finset.univ.filter (fun w ↦ ¬ good w)
  intro u
  by_contra hu
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image S
    (fun g : R.integralGroup μ ↦ R.pairing (g.val.val μ) μ)
    ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
  have bad := (Finset.mem_filter.mp hw).2
  have ne : w.val ≠ 1 := by
    intro e
    apply bad
    unfold good
    rw [e]
    exact ⟨le_rfl,fun _ ↦ rfl⟩
  obtain ⟨a,ha⟩ := R.integral_chamber μ hr hd w.val w.prop ne
  let s : R.integralGroup μ :=
    ⟨R.reflection a.val,Subgroup.subset_closure ⟨a.val,a.prop,rfl⟩⟩
  have hm : w.val.val μ - μ ∈ R.rootLattice := R.fullWeights.root.integral_le μ w.prop
  have hx := R.moved_integral (R.lattice_integer hm) a.val a.prop
  have hg : good (s*w) := by
    by_contra he
    have hle := hmax (s*w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    exact (R.pairing_strict a.val ha hx a.prop hr hd).not_ge hle
  obtain ⟨hp,hf⟩ := R.pairing_rise a.val ha hx (R.moved_integral hi a.val a.prop) hn
  apply bad
  refine ⟨hp.trans hg.1,fun he ↦ ?_⟩
  have he' := hp.antisymm (hg.1.trans he.ge)
  have ht : R.reflect a.val (w.val.val ν) = ν := hg.2 (he'.symm.trans he)
  exact (R.reflect a.val).injective (ht.trans (hf he').symm)

theorem orbit_pairing (hi : ν - μ ∈ R.weightGroup)
    (hr : R.RegularWeight μ) (hd : R.DominantWeight μ) (hn : R.DominantWeight ν)
    (w : R.weyl) (hw : w ∈ R.integralGroup μ) (hne : w.val ν ≠ ν) :
    R.pairing μ (w.val ν) < R.pairing μ ν := by
  obtain ⟨hle,hf⟩ := R.integral_maximum hi hr hd hn ⟨w⁻¹,(R.integralGroup μ).inv_mem hw⟩
  have e : R.pairing ((w⁻¹).val μ) ν = R.pairing μ (w.val ν) := by
    rw [← R.pairing_inv _ _ w]
    exact congrArg (fun x ↦ R.pairing x (w.val ν)) (w.val.apply_symm_apply μ)
  rw [← e]
  apply hle.lt_of_ne
  intro he
  exact hne ((congrArg w.val (hf he)).symm.trans (w.val.apply_symm_apply ν))

end Flag.Roots
end BMSZ.Counting.Continuation.AV
