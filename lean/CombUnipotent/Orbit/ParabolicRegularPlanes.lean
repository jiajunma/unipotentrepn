import CombUnipotent.Orbit.ParabolicResidualOrbits

/-! # Regular real planes and their classical group orbits in JAMS A.4(c) -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {F G P : Submodule ℂ V} {s : Kind}

structure RegularPlane (C : ClassicalSpace V) (o : Bool) (d : ℕ) (F : Submodule ℂ V) : Prop where
  stable : Hermitian.Stable C.J F
  dim : finrank ℂ F = d
  regular : RegularForm o C.B F

def Gr (C : ClassicalSpace V) (o : Bool) (d : ℕ) :=
  {F : Submodule ℂ V | RegularPlane C o d F}

def planeOrbits (C : ClassicalSpace V) (o : Bool) (d : ℕ) : Setoid (Gr C o d) where
  r F G := ∃ g, Preserves C C g ∧ F.val.map g.toLinearMap = G.val
  iseqv := by
    refine ⟨fun F ↦ ⟨_,Preserves.refl _,Submodule.map_id _⟩,?_,?_⟩
    · rintro F G ⟨g,hg,he⟩
      refine ⟨g.symm,hg.symm,?_⟩
      rw [← he]
      ext x
      constructor
      · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
        exact (g.symm_apply_apply w).symm ▸ hw
      · intro hx
        exact ⟨g x,⟨x,hx,rfl⟩,g.symm_apply_apply x⟩
    · rintro F G L ⟨g,hg,he⟩ ⟨k,hk,hf⟩
      refine ⟨g.trans k,hg.trans hk,?_⟩
      rw [← hf,← he]
      ext x
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨g w,⟨w,hw,rfl⟩,rfl⟩
      · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
        exact ⟨w,hw,rfl⟩

theorem planeOrbits_iff {o d} {F G : Gr C o d} :
    (planeOrbits C o d).r F G ↔ ∃ g ∈ C.realGroup, F.val.map g.toLinearMap = G.val :=
  ⟨fun ⟨g,hg,he⟩ ↦ ⟨g,hg.group,he⟩,fun ⟨g,hg,he⟩ ↦ ⟨g,⟨rfl,rfl,hg.1,hg.2⟩,he⟩⟩

namespace Reduction
variable (R R' : Reduction C N)

theorem planes_independent (hn : RealElement C N) (o : Bool) (d : ℕ) :
    Gr R.space o d = Gr R'.space o d := by
  obtain ⟨hb,hj⟩ := R.independent hn R'
  ext F
  exact ⟨fun h ↦ ⟨hj ▸ h.stable,h.dim,hb ▸ h.regular⟩,
    fun h ↦ ⟨hj.symm ▸ h.stable,h.dim,hb.symm ▸ h.regular⟩⟩

theorem action_independent (hn : RealElement C N) :
    R.space.realGroup = R'.space.realGroup := by
  obtain ⟨hb,hj⟩ := R.independent hn R'
  ext g
  change ((∀ x y, R.space.B (g x) (g y) = R.space.B x y) ∧
    ∀ x, R.space.J (g x) = g (R.space.J x)) ↔
    ((∀ x y, R'.space.B (g x) (g y) = R'.space.B x y) ∧
    ∀ x, R'.space.J (g x) = g (R'.space.J x))
  rw [hb,hj]

end Reduction
end BMSZ.Orbit.Parabolic
