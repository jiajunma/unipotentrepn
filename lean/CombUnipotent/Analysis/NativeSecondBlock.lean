import CombUnipotent.Analysis.NativeStar
import CombUnipotent.Analysis.SymplecticGrowthOscillator

/-! # The Cartan weight on the second block of (7.1) -/

noncomputable section
namespace BMSZ.Analysis
open RootDensity Polar ActualExtension Weights Symplectic LinearMap
open SectionTen.InductionStep

theorem ActualExtension.Ambient.second_rank {a b o : Signature} (h : Ambient a b o) :
    b.rank ≤ o.rank := by
  rw [Signature.rank,Signature.rank,h.left,h.right]
  rcases h.kinds with ⟨ho,_,hb⟩|⟨_,he⟩
  · rcases ho with ho|ho <;> rcases hb with hb|hb <;> rw [ho,hb] <;> simp
  rw [he]
  cases b.kind <;> simp <;> omega

theorem ActualExtension.Ambient.second_moments {a b o : Signature} (h : Ambient a b o)
    (t : Coord b.rank) (k : ℕ) :
    moments o.copies o.zeroWeights (embed h.second_rank t) k =
    a.dim + moments b.copies b.zeroWeights t k := by
  have hc : o.copies = b.copies := by
    rcases h.kinds with ⟨ho,_,hb⟩|⟨_,he⟩
    · rcases ho with ho|ho <;> rcases hb with hb|hb <;> unfold Signature.copies <;>
        rw [ho,hb]
    unfold Signature.copies
    rw [he]
  have he := Sharp.embed_moments h.second_rank t o.copies b.zeroWeights o.zeroWeights k
  rw [weights_dim o,hc,weights_dim b,h.dim,Nat.cast_add] at he
  rw [hc]
  linarith

namespace Sharp
variable {A U R : ClassicalGroup} (d : OrthogonalSum R.space A.space U.space)
  {a : R.space.realGroup} {b : U.space.realGroup} (ha : d.Diagonal a 1 b)

include ha

theorem gram_second : d.Diagonal (R.space.polarGram a) 1 (U.space.polarGram b) := by
  intro x
  apply d.e.symm.injective
  apply R.space.inverter.val.injective
  apply d.e.injective
  rw [d.e.symm_apply_apply]
  change d.e (R.space.inverter.val
    (R.space.inverter.val.symm (a.val.symm (R.space.L (a.val x))))) =
    d.e (R.space.L (d.e.symm _))
  rw [LinearEquiv.apply_symm_apply,ha.inverse d,d.quarter,d.quarter,d.e.apply_symm_apply,ha]
  apply Prod.ext
  · rfl
  · change b.val.symm (U.space.L (b.val (d.e x).2)) =
      U.space.inverter.val (U.space.inverter.val.symm _)
    rw [LinearEquiv.apply_symm_apply]
    rfl

theorem gram_second_trace (k : ℕ) :
    (trace ℂ R.V ((R.space.polarGram a).val.toLinearMap ^ k)).re =
      A.sig.dim + (trace ℂ U.V ((U.space.polarGram b).val.toLinearMap ^ k)).re := by
  have h (k : ℕ) (x : R.V) :
      d.e (((R.space.polarGram a).val.toLinearMap ^ k) x) =
      ((d.e x).1, ((U.space.polarGram b).val.toLinearMap ^ k) (d.e x).2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      change d.e ((R.space.polarGram a).val _) = _
      rw [gram_second d ha,ih]
      rfl
  have he : d.e.conj ((R.space.polarGram a).val.toLinearMap ^ k) =
      LinearMap.prodMap (LinearMap.id : A.V →ₗ[ℂ] A.V) ((U.space.polarGram b).val.toLinearMap ^ k) := by
    apply LinearMap.ext
    intro z
    change d.e (((R.space.polarGram a).val.toLinearMap ^ k) (d.e.symm z)) = _
    rw [h,d.e.apply_symm_apply]
    rfl
  rw [← trace_conj' _ d.e,he,trace_prodMap',trace_id,A.rank,Complex.add_re,Complex.natCast_re]

end Sharp

namespace SectionTen.InductionStep.ClassicalGroup.Block.System
variable {A U R : ClassicalGroup} (B : Block.System A U R)

theorem coord_second (y : U.G) : R.native.coord (B.ι y) =
    embed B.signature.second_rank (U.native.coord y) := by
  have hr := R.matrix.coord_ordered R.sig R.native.matched.fits (R.native.cover.proj (B.ι y))
  change Antitone (R.native.coord (B.ι y)) ∧ (∀ i, 0 ≤ R.native.coord (B.ι y) i) at hr
  have ht := embed_chamber (o := R.sig) B.signature.second_rank
    (U.matrix.coord_chamber U.sig U.native.matched.fits (U.native.cover.proj y))
  apply moments_injective (c := R.sig.copies) (z := R.sig.zeroWeights)
    (by rcases R.sig.copies_cases with h | h <;> omega) hr.1 _ hr.2
  · intro i
    unfold embed ActualExtension.extend unsigned
    split <;> simp
  · funext k
    have he := B.diagonal 1 y
    rw [map_one, one_mul, map_one] at he
    rw [B.signature.second_moments, ← Sharp.coord_moments, ← Sharp.coord_moments]
    exact Sharp.gram_second_trace B.space he k
  · intro i j hij
    rcases hij.eq_or_lt with h | h
    · rw [h]
    · exact (le_abs_self _).trans (ht.1 i j h)

theorem weight_second (y : U.G) :
    RadialGrowth.weight R.native.coord (B.ι y) = RadialGrowth.weight U.native.coord y := by
  rw [RadialGrowth.weight, B.coord_second, mass_embed]
  rfl

end SectionTen.InductionStep.ClassicalGroup.Block.System
end BMSZ.Analysis
