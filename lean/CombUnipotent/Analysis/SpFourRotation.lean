import CombUnipotent.Analysis.SpFourBlock

/-! # Compact rotations of the two Hermitian eigenspaces -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour
open Witt
open QFour (spaceForm)
open QMat (Column)

theorem J_orth (x y : Space) : form x (J y) = form (J x) y := by
  rw [← J_form x (J y),JJ]

theorem Jmap_right (q : Quat) (x : Space) :
    Jmap (QFour.datum.R q x) = QFour.datum.R q (Jmap x) := rfl

theorem commute_J (k : K) (x : Space) : act k.val (J x) = J (act k.val x) := by
  apply datum.separate
  intro v
  obtain ⟨y,rfl⟩ := (act k.val).surjective v
  rw [datum.symm,datum.symm (J _)]
  exact (dot_compact k y (J x)).trans (preserves k.val y x).symm

def lift (U : Space →ₗ[ℝ] Space) (hi : ∀ x y, form (U x) (U y) = form x y)
    (hJ : ∀ x, U (J x) = J (U x))
    (hc : ∀ r x, U (right r x) = right r (U x)) : K := by
  have hin : Function.Injective U := by
    intro x y he
    apply sub_eq_zero.mp
    apply spaceForm.positive
    change form _ _ = 0
    rw [← hi,map_sub,he,sub_self]
    exact spaceForm.zero _
  let L := (LinearEquiv.ofBijective U
    ⟨hin,LinearMap.injective_iff_surjective.mp hin⟩).toContinuousLinearEquiv
  have hd (x y : Space) : dot (U x) (U y) = dot x y :=
    (spaceForm.re (U x) (U y)).symm.trans
      ((congrArg (fun q : Quat ↦ q.1.re) (hi x y)).trans (spaceForm.re x y))
  refine ⟨⟨(L.toContinuousLinearMap,L.symm.toContinuousLinearMap),
    (good_iff _).mpr ⟨L.symm_apply_apply,L.apply_symm_apply,?_,hc⟩⟩,hd⟩
  intro x y
  rw [← hd x (J y),hJ]
  rfl

theorem retract_J {p : Space} {c : ℝ} (hp : J p = c • p) (q : Quat) (x : Space) :
    spaceForm.retract p q (J x) = J (spaceForm.retract p q x) := by
  have he : spaceForm.h p (J x) = c • spaceForm.h p x := by
    have hx : spaceForm.h p (J x) = spaceForm.h (J p) x := J_orth _ _
    rw [hx,hp,spaceForm.flip x,spaceForm.smul,adj_smul,← spaceForm.flip]
  rw [spaceForm.retract_eq,spaceForm.retract_eq,he,mul_smul_right,spaceForm.R_scale]
  change c • right _ p = J (right _ p)
  rw [J_right,hp]
  exact (map_smul (QFour.datum.R _) c p).symm

theorem rotate {c : ℝ} (x y : Space) (hx : J x = c • x) (hy : J y = c • y)
    (h : spaceForm.h x x = spaceForm.h y y) :
    ∃ k : K, act k.val x = y ∧
      ∀ z, spaceForm.h x z = 0 → spaceForm.h y z = 0 → act k.val z = z := by
  by_cases he : x = y
  · exact ⟨1,he,fun _ _ _ ↦ rfl⟩
  let p := x-y
  let d := spaceForm.h p x
  have hp : J p = c • p := by
    change Jmap (x-y) = c • (x-y)
    rw [map_sub,smul_sub]
    exact congrArg₂ (·-·) hx hy
  have he₁ : spaceForm.h p p = d + adj d := spaceForm.difference x y h
  have hne : d ≠ 0 := by
    intro e₁
    rw [e₁,QMat.adj_zero,add_zero] at he₁
    exact he (sub_eq_zero.mp (spaceForm.positive he₁))
  obtain ⟨q,hq,hq'⟩ := Hermitian.inverse d hne
  have hi : mul (mul (adj q) (spaceForm.h p p)) q = q + adj q := by
    rw [he₁,Hermitian.correction hq]
  let k := lift (spaceForm.reflection p q) (spaceForm.reflection_iso hi)
    (fun v ↦ by
      rw [spaceForm.reflection_eq,spaceForm.reflection_eq,retract_J hp]
      exact (map_sub Jmap v (spaceForm.retract p q v)).symm)
    (fun a v ↦ by
      change spaceForm.reflection p q (QFour.datum.R a v) =
        QFour.datum.R a (spaceForm.reflection p q v)
      rw [spaceForm.reflection_eq,spaceForm.reflection_eq,spaceForm.retract_right,map_sub])
  refine ⟨k,?_,?_⟩
  · change x - QFour.datum.R (mul q d) p = y
    rw [hq',spaceForm.R_e,sub_sub_cancel]
  · intro z hx' hy'
    change z - QFour.datum.R (mul q (spaceForm.h (x-y) z)) p = z
    rw [spaceForm.left_sub,hx',hy',sub_zero,QMat.mul_zero,spaceForm.R_zero,sub_zero]

end BMSZ.Analysis.Principal.Model.SpFour
