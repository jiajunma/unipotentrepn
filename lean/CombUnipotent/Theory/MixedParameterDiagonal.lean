import CombUnipotent.Theory.MixedParameterPartner

/-! # Lifting diagonal blocks into the real matrix stabilizer -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Module LinearMap ClassicalSpace Orbit.Isotropic
variable {S : Stage} {P : Submodule ℂ S.V} (hp : Isotropic S.space P)
  (g : stabilizer S P)

  (a : centralizing hp.real.op) (b : hp.adapted.space.realGroup)

include a b in
theorem diagonal :
    ∃ f : S.space.realGroup, (∀ x : P, f.val x = a.val x) ∧
      (∀ y : Isotropic.middle S.space P, f.val y = b.val y) := by
  let t := a.val.prodCongr (b.val.prodCongr (hp.partnerAction a.val))
  let f := (hp.coordinates.symm.trans t).trans hp.coordinates
  have he (x) : f (hp.coordinates x) = hp.coordinates (t x) := by simp [f]
  have hb : f ∈ S.space.isometryGroup := by
    intro x y
    obtain ⟨x,rfl⟩ := hp.coordinates.surjective x
    obtain ⟨y,rfl⟩ := hp.coordinates.surjective y
    rw [he,he,hp.bilinear,hp.bilinear]
    simp only [Parabolic.witt,t,LinearEquiv.prodCongr_apply,hp.partner_action]
    rw [b.property.1]
  have hj : f ∈ centralizing S.space.J := by
    intro x
    obtain ⟨x,rfl⟩ := hp.coordinates.surjective x
    have hr (y : Isotropic.Blocks S.space P) :
        S.space.J (hp.coordinates y) =
          hp.coordinates (hp.real.op y.1,hp.adapted.space.J y.2.1,hp.partner.real.op y.2.2) := by
      rw [coordinates_apply,map_add,map_add]
      rfl
    rw [he,hr,hr,he]
    simp only [t,LinearEquiv.prodCongr_apply]
    rw [a.property x.1,b.property.2 x.2.1,partner_real hp]
  refine ⟨⟨f,hb,hj⟩,?_,?_⟩
  · intro x
    simpa [t,coordinates_apply] using he (x,0,0)
  · intro y
    simpa [t,coordinates_apply] using he (0,y,0)

/-- The intrinsic pair of Levi blocks. -/
def blocks : stabilizer S P →* centralizing hp.real.op × hp.adapted.space.realGroup :=
  (restriction hp).prod (coreAction hp)

theorem onto : Function.Surjective (blocks hp) := by
  rintro ⟨a,b⟩
  obtain ⟨f,ha,hb⟩ := diagonal hp a b
  have hf : f ∈ stabilizer S P := by
    intro x
    constructor
    · intro h
      obtain ⟨u,hu⟩ := a.val.surjective ⟨_,h⟩
      have : u.val = x := f.val.injective ((ha u).trans (congrArg Subtype.val hu))
      exact this ▸ u.property
    intro h
    exact (ha ⟨x,h⟩).symm ▸ (a.val ⟨x,h⟩).property
  refine ⟨⟨f,hf⟩,Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    apply LinearEquiv.ext
    exact fun x ↦ Subtype.ext (ha x)
  · apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    apply core_unique
    change f.val y - (b.val y).val ∈ P
    rw [hb,sub_self]
    exact P.zero_mem

end Flag

end BMSZ.Theory.MixedParameter
