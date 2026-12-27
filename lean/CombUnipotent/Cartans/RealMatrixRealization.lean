import CombUnipotent.Cartans.RealMatrixPresentation
import CombUnipotent.Cartans.RealMatrixChoose

/-! # Conjugating the complete special real centralizer to the matrix torus -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End FormData Change
variable {V I J : Type} [AddCommGroup V] [Module ℂ V] [Fintype I] [Fintype J]
  {C : ClassicalSpace V} {D : FormData I} {E : FormData J} {X : End ℂ V}

/-- Centralizer in the real determinant-one group of the original
classical space. All transformations here act on the original space. -/
def centralizer (C : ClassicalSpace V) (S : Set (End ℂ V)) : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {g | g ∈ C.realGroup ∧ LinearMap.det g.toLinearMap = 1 ∧
    ∀ X ∈ S, Commute X g.toLinearMap}
  one_mem' := ⟨C.realGroup.one_mem,LinearMap.det_id,fun X _ ↦ Commute.one_right X⟩
  mul_mem' {x y} hx hy := by
    refine ⟨C.realGroup.mul_mem hx.1 hy.1,?_,fun A h ↦ (hx.2.2 A h).mul_right (hy.2.2 A h)⟩
    change LinearMap.det (x.toLinearMap.comp y.toLinearMap) = 1
    rw [LinearMap.det_comp,hx.2.1,hy.2.1,mul_one]
  inv_mem' {x} hx := by
    refine ⟨C.realGroup.inv_mem hx.1,?_,fun A h ↦ ?_⟩
    · have he := LinearMap.det_comp x.toLinearMap x.symm.toLinearMap
      have hh : x.toLinearMap.comp x.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun y ↦ x.apply_symm_apply y
      rw [hh,LinearMap.det_id,hx.2.1,one_mul] at he
      exact he.symm
    · apply LinearMap.ext
      intro y
      have he : A (x (x.symm y)) = x (A (x.symm y)) := DFunLike.congr_fun (hx.2.2 A h).eq _
      rw [x.apply_symm_apply] at he
      exact (x.eq_symm_apply.mpr he.symm)

def realizes (C : ClassicalSpace V) (H : Subgroup (V ≃ₗ[ℂ] V)) (D : FormData I)
    (T : Set (Vec I)) : Prop :=
  ∃ P : Isometry C D.space,
    (∀ g ∈ H, ∃ z ∈ T, ∀ x, P.map (g x) = scales z (P.map x)) ∧
    (∀ z ∈ T, ∃ g ∈ H, ∀ x, P.map (g x) = scales z (P.map x))

theorem compare {H : Subgroup (V ≃ₗ[ℂ] V)} {T : Set (Vec I)} {U : Set (Vec J)}
    (h : realizes C H D T) (k : realizes C H E U) : conjugate D E T U := by
  obtain ⟨P,hp,hp'⟩ := h
  obtain ⟨Q,hq,hq'⟩ := k
  let F := P.symm.trans Q
  refine ⟨F.map,F.B,F.J,?_,?_⟩
  · intro z hz
    obtain ⟨g,hg,he⟩ := hp' z hz
    obtain ⟨w,hw,hf⟩ := hq g hg
    refine ⟨w,hw,fun y ↦ ?_⟩
    obtain ⟨x,rfl⟩ := P.map.surjective y
    change Q.map (P.map.symm _) = scales w (Q.map (P.map.symm _))
    rw [← he,P.map.symm_apply_apply,P.map.symm_apply_apply,hf]
  · intro w hw
    obtain ⟨g,hg,hf⟩ := hq' w hw
    obtain ⟨z,hz,he⟩ := hp g hg
    refine ⟨z,hz,fun y ↦ ?_⟩
    obtain ⟨x,rfl⟩ := P.map.surjective y
    change Q.map (P.map.symm _) = scales w (Q.map (P.map.symm _))
    rw [← he,P.map.symm_apply_apply,P.map.symm_apply_apply,hf]

theorem Presentation.realization (P : Presentation C X D) {T : Set (Vec I)}
    (hm : maximal D T) : realizes C (centralizer C {X}) D T := by
  refine ⟨P.iso,?_,?_⟩
  · rintro g ⟨hg,hd,hc⟩
    obtain ⟨z,hz⟩ := P.is_diagonal g (hc X rfl)
    have h := (hm.2 _ (P.iso.transfer_real hg) ((P.iso.transfer_det g).trans hd)).mp
      (centralizes_of_scale _ _ hz)
    obtain ⟨w,hw,he⟩ := h
    exact ⟨w,hw,fun x ↦ (P.iso.transfer_map g x).symm.trans (he _)⟩
  · intro z hz
    obtain ⟨f,hf,hd,he⟩ := hm.1 z hz
    let g := P.iso.symm.transfer f
    have hg (x : V) : P.iso.map (g x) = scales z (P.iso.map x) :=
      (P.iso.map.apply_symm_apply (f (P.iso.map x))).trans (he _)
    refine ⟨g,⟨P.iso.symm.transfer_real hf,(P.iso.symm.transfer_det _).trans hd,?_⟩,hg⟩
    intro Y hY
    change Y = X at hY
    subst Y
    apply LinearMap.ext
    intro x
    apply P.iso.map.injective
    change P.iso.map (X (g x)) = P.iso.map (g (X x))
    rw [P.diagonal,hg,hg,P.diagonal]
    funext i
    exact mul_right_comm _ _ _

variable [FiniteDimensional ℂ V] {U : Type} [AddCommGroup U] [Module ℝ U]

theorem Family.centralizer (F : Family C U I) :
    ∃ R : Element C, R.op ∈ Set.range F.op ∧
      centralizer C (Set.range F.op) = centralizer C {R.op} := by
  obtain ⟨R,hr,hc⟩ := F.choose
  refine ⟨R,hr,?_⟩
  apply Subgroup.ext
  intro g
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact ⟨fun h _ he ↦ (show _ = R.op from he).symm ▸ h R.op hr,
    fun h _ ⟨v,hv⟩ ↦ hv ▸ (hc _).mp (h R.op rfl) v⟩

end BMSZ.Counting.RealMatrix.Regular
