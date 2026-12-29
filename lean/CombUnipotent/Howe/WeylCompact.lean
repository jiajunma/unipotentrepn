import CombUnipotent.Howe.WeylInvariants
import CombUnipotent.AC.FullArc

/-!
# Compact forms of both full complex isometry groups

Keep the original bilinear form and the original Howe space. On
each factor replace the grading by the identity and use the
positive real structure. These compact groups need not be the
maximal compact subgroups of the original real pair.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module BMSZ.Howe BMSZ.AC.Isometry
open scoped Classical

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {a : V ≃ₗ[ℂ] V} {b : W ≃ₗ[ℂ] W}

omit [FiniteDimensional ℂ V] in
theorem commute_positive (ha : a ∈ (positive C).compactGroup) (x : V) :
    C.L (C.J (a x)) = a (C.L (C.J x)) := by
  have h : C.d • C.L (C.J (a x)) = a (C.d • C.L (C.J x)) := ha.1.2 x
  rw [map_smul] at h
  exact smul_right_injective _ (show C.d ≠ 0 by
    intro hz
    simpa [hz] using C.d_sq) h

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem hom_positive (ha : a ∈ (positive C).compactGroup)
    (hb : b ∈ (positive D).compactGroup) (f : V →ₗ[ℂ] W) :
    C.homL D (C.homJ D (howeAction (a,b) f)) =
      howeAction (a,b) (C.homL D (C.homJ D f)) := by
  ext x
  obtain ⟨y,rfl⟩ := a.surjective x
  simp only [homL_apply,homJ_apply,howeAction_apply,map_smul,C.comm,C.commute_positive ha,
    a.symm_apply_apply,D.commute_positive hb]

omit [FiniteDimensional ℂ W] in
theorem positive_isometry (hd : C.IsHoweDual D) (ha : a ∈ (positive C).compactGroup)
    (hb : b ∈ (positive D).compactGroup) (f g : V →ₗ[ℂ] W) :
    (C.howeSpace D hd).h (howeAction (a,b) f) (howeAction (a,b) g) =
      (C.howeSpace D hd).h f g := by
  rw [h,h,(C.howeSpace D hd).L_move,(C.howeSpace D hd).L_move]
  have hl : (C.howeSpace D hd).L ((C.howeSpace D hd).J (howeAction (a,b) g)) =
      howeAction (a,b) ((C.howeSpace D hd).L ((C.howeSpace D hd).J g)) :=
    C.hom_positive D ha hb g
  rw [hl,C.howeAction_mem_isometryGroup D hd (a := a) (b := b) ha.1.1 hb.1.1]

end BMSZ.ClassicalSpace
