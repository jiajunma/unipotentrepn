import CombUnipotent.Theory.MixedParameterCoverLift

/-! # The parabolic cover is the fibre product over the matrix Levi -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Module MetaplecticLevi
variable {T : Tower} {C : Charts T} {z w : Signs} {S R : Stage}
  {P : Submodule ℂ S.V} (hp : Isotropic S.space P) {b : DualPart}
  (u : Position C S .M z) (v : Position C R .M w)
  (o : hp.adapted.space.gradingSignature = R.signs) (n : finrank ℂ P = b.sum)
  (c : S.toClassicalGroup.CoverData) (d : R.toClassicalGroup.CoverData)

namespace CoverLift
variable {hp u v o n c d} (a : CoverLift hp u v o n c d)


theorem separate : Function.Injective (fun q : parabolic u P ↦ (projection u q.val,a.map q)) := by
  intro x y he
  have h : projected u P (x*y⁻¹) = 1 := by
    rw [map_mul,map_inv,mul_inv_eq_one]
    exact Subtype.ext (congrArg Prod.fst he)
  rcases (flag_kernel u c _).mp h with e|e
  · exact mul_inv_eq_one.mp e
  · have h' : a.map (x*y⁻¹) = 1 := by
      rw [map_mul,map_inv,mul_inv_eq_one]
      exact congrArg Prod.snd he
    rw [e,a.kernel] at h'
    exact (epsilon_ne _ _ _ h').elim

theorem pair (g : stabilizer S P) (y : MetaplecticLevi.Levi v d b)
    (e : forget v d b y = metaplectic hp u v o n g) :
    ∃! q, projected u P q = g ∧ a.map q = y := by
  obtain ⟨q,rfl⟩ := projected_onto u P g
  have hs : ∃ z, projected u P z = projected u P q ∧ a.map z = y := by
    rcases (forget_fiber v d b y (a.map q)).mp (e.trans (a.over q).symm) with h|h
    · exact ⟨q,rfl,h.symm⟩
    · refine ⟨sign u c * q,?_,?_⟩
      · rw [map_mul,sign_projects,one_mul]
      · rw [map_mul,a.kernel,h]
  obtain ⟨z,hz⟩ := hs
  exact ⟨z,hz,fun w hw ↦ a.separate
    (Prod.ext (congrArg Subtype.val (hw.1.trans hz.1.symm)) (hw.2.trans hz.2.symm))⟩

theorem surjective : Function.Surjective a.map := by
  intro y
  obtain ⟨g,hg⟩ := metaplectic_onto hp u v o n (forget v d b y)
  obtain ⟨q,hq,_⟩ := a.pair g y hg.symm
  exact ⟨q,hq.2⟩

end CoverLift
end Flag

end BMSZ.Theory.MixedParameter
