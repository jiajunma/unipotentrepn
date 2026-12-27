import CombUnipotent.Analysis.PositiveMultiplier

/-! # Normalized projective actions for the two auxiliary classical summands -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Heisenberg ClassicalSpace CompactFrame
open scoped InnerProductSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}
  {l : ℕ}

namespace Adapted
variable (F : Adapted C l) (g : C.realGroup) (hd : C.d = -1)

omit [FiniteDimensional ℂ V] in
include hd in
theorem alternating_eq (x y : Phase l) :
    alternating (read l x) (read l y) = (C.B (F.vec x) (F.vec y)).re := by
  rw [read_form,F.inner,ClassicalSpace.h,F.fixed,F.vec_turn,map_neg,C.L_sq,
    hd,neg_one_smul,neg_neg]

def canonical (F : Adapted C l) (g : C.realGroup) (hd : C.d = -1) : Canonical l where
  act := (read l).toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap (F.act g)).comp (read l).symm.toContinuousLinearMap)
  form x y := by
    obtain ⟨x,rfl⟩ := (read l).surjective x
    obtain ⟨y,rfl⟩ := (read l).surjective y
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply,LinearMap.coe_toContinuousLinearMap']
    rw [F.alternating_eq hd,F.alternating_eq hd,F.act_vec,F.act_vec,g.property.1]

omit [FiniteDimensional ℂ V] in
theorem canonical_read (x : Phase l) :
    (F.canonical g hd).act (read l x) = read l (F.act g x) := by
  change read l (F.act g ((read l).symm (read l x))) = _
  rw [(read l).symm_apply_apply]

omit [FiniteDimensional ℂ V] in
theorem canonical_point (x : Phase l) (z : ℝ) :
    (F.canonical g hd).point (point x z) = point (F.act g x) z := by
  change Point.mk ((F.canonical g hd).act (read l x)).1
    ((F.canonical g hd).act (read l x)).2 z = _
  rw [F.canonical_read]
  rfl

end Adapted

variable {h : C.IsHoweDual D} (F : Adapted (C.howeSpace D h) l)
  {m n c z z' : ℕ} {t : Analysis.Coord m} {r : Analysis.Coord n}
  {g : C.realGroup} {k : D.realGroup}

omit [FiniteDimensional ℂ W] in
theorem pair_positive_lift (P : Factor g c z t) (Q : Factor k c z' r) :
    ∃ T, (F.canonical (pair h g k) rfl).Implements T ∧ T.Positive := by
  obtain ⟨T,he⟩ := (F.canonical (pair h g k) rfl).exists_implementer
  obtain ⟨L⟩ := normal (rotations l) F P Q T
    (fun x s ↦ (he (point x s)).trans (F.canonical_point _ _ x s))
  obtain ⟨ζ,hζ,hv⟩ := L.vacuum (rotations l).unitary
  have hn : 0 < ‖T.value‖ := (hv.abs hζ).symm ▸ Vacuum.coefficient_pos ..
  let u : ℂ := (↑‖T.value‖ : ℂ) / T.value
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hn.le,div_self hn.ne']
  refine ⟨T.rotate u hu,he,_,hn,?_⟩
  rw [(T.rotate u hu).value_smul T (ζ := u) (fun _ ↦ rfl)]
  exact div_mul_cancel₀ _ (norm_pos_iff.mp hn)

end BMSZ.Analysis.Symplectic
