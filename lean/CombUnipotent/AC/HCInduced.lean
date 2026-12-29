import CombUnipotent.AC.HCQuotient
import CombUnipotent.AC.HCStrict
import CombUnipotent.AC.Upper

/-! # The good filtrations induced on both ends of a short exact sequence -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Polarized Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}
variable [FiniteDimensional ℂ V]
  (e : Sequence M N R) {F : Layers V Y} (hF : Good F N.K)
  (ha : ∀ u, F.act u = N.D (direction Q u))

namespace Sequence

abbrev actions (M : HC s X) (u : Coordinate V) := M.D (direction Q u)

include ha in
theorem left_acts (u : Coordinate V) (x : X) : e.j (actions M u x) = F.act u (e.j x) := by
  rw [ha]
  exact e.left.lie _ _

include ha in
theorem right_acts (u : Coordinate V) (y : Y) : e.p (F.act u y) = actions R u (e.p y) := by
  rw [ha]
  exact e.right.lie _ _

def pull (ha : ∀ u, F.act u = N.D (direction Q u)) : Layers V X :=
  inverse F e.j (actions M) e.inj (e.left_acts ha)

def push (ha : ∀ u, F.act u = N.D (direction Q u)) : Layers V Z :=
  F.image e.p (actions R) (e.right_acts ha)

theorem pull_space (n : ℕ) : (e.pull ha).space n = (F.space n).comap e.j := rfl

theorem push_space (n : ℕ) : (e.push ha).space n = (F.space n).map e.p := rfl

theorem pull_maps : Layers.Maps (e.pull ha) F e.j :=
  inverse_maps F e.j (actions M) e.inj (e.left_acts ha)

theorem push_maps : Layers.Maps F (e.push ha) e.p :=
  F.maps e.p (actions R) (e.right_acts ha)

include hF

/-- Finite generation of the submodule of symbols gives the eventual
recurrence. This uses Noetherianity of the middle graded module. -/
theorem good_pull : Good (e.pull ha) M.K := by
  have hn := N.noetherian hF ha
  have hf (n) : FiniteDimensional ℂ ((e.pull ha).space n) := by
    have := hF.finite n
    exact inverse_degree F e.j _ e.inj (e.left_acts ha) n
  refine ⟨hf,fun x ↦ hF.exhaustive (e.j x),?_,?_⟩
  · intro g n x hx
    change e.j (M.K g x) ∈ F.space n
    rw [e.left.compact]
    exact hF.stable _ _ _ hx
  · exact ((e.pull ha).finite_iff_recurrence hf).mp
      (inverse_finite F e.j _ e.inj (e.left_acts ha))

theorem good_push : Good (e.push ha) R.K := by
  have hf (n) : FiniteDimensional ℂ ((e.push ha).space n) := by
    have := hF.finite n
    rw [push_space]
    infer_instance
  refine ⟨hf,?_,?_,?_⟩
  · intro z
    obtain ⟨y,rfl⟩ := e.onto z
    obtain ⟨n,hy⟩ := hF.exhaustive y
    exact ⟨n,y,hy,rfl⟩
  · rintro g n _ ⟨y,hy,rfl⟩
    exact ⟨_,hF.stable g n y hy,e.right.compact g y⟩
  · have := hF.fg
    exact ((e.push ha).finite_iff_recurrence hf).mp (F.image_finite e.p _ (e.right_acts ha))

end Sequence

end BMSZ.AC.HC
