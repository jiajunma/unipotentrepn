import CombUnipotent.Howe.WeylSupport
import CombUnipotent.Annihilator.FiniteDominant
import CombUnipotent.Annihilator.Invariant
import CombUnipotent.Annihilator.WeightLifting

/-! # Weyl invariance with multiplicities on a finite Cartan eigenbasis -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

namespace Flag.Roots
variable (R : B.Roots) {M : Fibre D.U} {n : ℕ} {b : Basis (Fin n) ℂ M.V}
  {w : Fin n → B.Weight} (he : B.EigenBasis (M := M) b w)

include he

theorem finite_weight_count (μ : B.Weight) :
    finrank ℂ (B.spaceAt M μ) = ((Finset.univ.val.map w).count μ) := by
  rw [(he.dimensions μ (by infer_instance)).2,Multiset.count_map,← Finset.filter_val]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [eq_comm (a := μ)]
  rfl

theorem finite_weight_reflect (a : R.positive) :
    (Finset.univ.val.map w).map (R.reflect a) = Finset.univ.val.map w := by
  have ht (H : B.h) : Triangular b (M.d (D.gen H.val)) (fun i ↦ w i H) := by
    intro i
    rw [(B.at_iff _ _ _).mp (he i) H,sub_self]
    exact Submodule.zero_mem _
  obtain ⟨l,hl⟩ := R.reflection_paths a
  apply PairTest.same (M := M) (b := b) (l := l)
  intro x y hxy
  obtain ⟨H,hH⟩ : ∃ H, x H ≠ y H := by
    by_contra! h
    exact hxy (LinearMap.ext h)
  refine ⟨fun z ↦ z H,⟨_,_,hl H,ht H,?_⟩,hH⟩
  simp_rw [dual_eval]
  exact ht _

theorem finite_profile_reflect (a : R.simples) (μ : B.Weight) :
    R.profile M (R.reflect a.val μ + a.val.val) = R.profile M μ := by
  have h := Multiset.count_map_eq_count' (R.reflect a.val)
    (Finset.univ.val.map w) (R.reflect a.val).injective (μ-R.rho)
  rw [R.finite_weight_reflect he a.val,WeightSequence.shift_rho R a] at h
  simp only [profile,finite_weight_count he,h]

end Flag.Roots

end BMSZ.Counting.Continuation.AV
