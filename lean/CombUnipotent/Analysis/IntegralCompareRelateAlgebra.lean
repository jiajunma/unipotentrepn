import CombUnipotent.Analysis.IntegralCompareRelated

/-! # Linearity and compact equivariance of the common-lift relation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {F G : Layers V X}
variable {k l : ℤ} {x x' : F.Gr} {y y' : G.Gr}

theorem Related.zero : F.Related G k 0 0 :=
  ⟨0,0,map_zero _,map_zero _,fun _ ↦ rfl⟩

theorem Related.add (h : F.Related G k x y) (g : F.Related G k x' y') :
    F.Related G k (x+x') (y+y') := by
  obtain ⟨z,w,rfl,rfl,h⟩ := h
  obtain ⟨u,v,rfl,rfl,g⟩ := g
  exact ⟨z+u,w+v,map_add _ _ _,map_add _ _ _,fun i ↦ congrArg₂ (· + ·) (h i) (g i)⟩

theorem Related.sub (h : F.Related G k x y) (g : F.Related G k x' y') :
    F.Related G k (x-x') (y-y') := by
  obtain ⟨z,w,rfl,rfl,h⟩ := h
  obtain ⟨u,v,rfl,rfl,g⟩ := g
  exact ⟨z-u,w-v,map_sub _ _ _,map_sub _ _ _,fun i ↦ congrArg₂ (· - ·) (h i) (g i)⟩

theorem Related.scalar (h : F.Related G k x y) (c : ℂ) :
    F.Related G k (c • x) (c • y) := by
  obtain ⟨z,w,rfl,rfl,h⟩ := h
  exact ⟨c • z,c • w,map_smul _ _ _,map_smul _ _ _,fun i ↦ congrArg (c • ·) (h i)⟩

theorem Related.symbol (h : F.Related G k x y) (ha : F.act = G.act) (a : Coordinate V) :
    F.Related G k (F.symbol a x) (G.symbol a y) := by
  obtain ⟨z,w,rfl,rfl,h⟩ := h
  refine ⟨F.shift a z,G.shift a w,rfl,rfl,fun i ↦ ?_⟩
  rw [readZ_shift,readZ_shift,ha,h,add_sub_right_comm]

theorem Related.poly (h : F.Related G k x y) (ha : F.act = G.act) (p : Poly V) :
    F.Related G k (p • x) (p • y) := by
  induction p using MvPolynomial.induction_on generalizing x y with
  | C c =>
    rw [F.smul_eq,G.smul_eq,Symbol.scalar,Symbol.scalar]
    exact h.scalar c
  | add p q hp hq =>
    rw [add_smul,add_smul]
    exact (hp h).add (hq h)
  | mul_X p a hp =>
    rw [mul_smul,mul_smul,F.X_smul,G.X_smul]
    exact hp (h.symbol ha a)

variable {H K D : Type*} [Group H] [Group K] [Fintype D] [TopologicalSpace X]
  {P : Paths V H D} {i : K →* H} {t : H → X →L[ℂ] X}

theorem Related.compact (h : F.Related G k x y) (hF : Good P i t F)
    (hG : Good P i t G) (u : K) :
    F.Related G k (hF.compact u x) (hG.compact u y) := by
  obtain ⟨z,w,rfl,rfl,h⟩ := h
  exact ⟨hF.sequence u z,hG.sequence u w,rfl,rfl,fun n ↦ congrArg (t (i u)) (h n)⟩

end BMSZ.Analysis.SectionTen.Moment.Layers
