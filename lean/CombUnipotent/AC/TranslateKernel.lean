import CombUnipotent.AC.ActionCovariance

/-! # Joint separation and the annihilator intersection over all components -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

variable (e : AV.SimpleImage M.fibre)

/-- Here the quotient map is only a map of differentiated modules. -/
def simpleMap : X →ₗ[ℂ] e.Q.V := e.q

theorem simpleMap_at (x : X) (u : algebra Q) :
    simpleMap e (atVector M x u) = e.Q.d u (simpleMap e x) :=
  e.linear u x

theorem simpleMap_separates (hi : M.Irreducible) (x : X)
    (hx : ∀ k, simpleMap e (M.K k x) = 0) : x = 0 := by
  let S := ⨅ k, LinearMap.ker ((simpleMap e).comp (M.K k))
  have hs (y : X) : y ∈ S ↔ ∀ k, simpleMap e (M.K k y) = 0 := by
    simp only [S,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply]
  have h : M.Invariant S := by
    constructor
    · intro g y hy
      apply (hs _).mpr
      intro k
      have he := (hs _).mp hy (k*g)
      rw [map_mul] at he
      exact he
    intro a y hy
    apply (hs _).mpr
    intro k
    have hg : atVector M y (ι ℂ (show matrixLie Q from a)) = M.D a y := by
      change M.fibre.d (ι ℂ (show matrixLie Q from a)) y = _
      rw [M.generator]
      rfl
    rw [← hg,covariance,simpleMap_at,(hs _).mp hy k,map_zero]
  rcases hi.2 _ h with hb|ht
  · have hy := (hs _).mpr hx
    rwa [hb,Submodule.mem_bot] at hy
  have := e.simple.1
  obtain ⟨y,hy⟩ := exists_ne (0 : e.Q.V)
  obtain ⟨v,rfl⟩ := e.surj y
  have h0 := (hs v).mp (by rw [ht]; exact Submodule.mem_top) 1
  rw [map_one] at h0
  exact (hy h0).elim

theorem ann_translates (hi : M.Irreducible) :
    M.fibre.ann = ⨅ k, Isometry.translate (Isometry.image s k) e.Q.ann := by
  apply le_antisymm
  · refine le_iInf fun k u hu ↦ (Isometry.mem_translate _ _ _).mpr (mem.mpr ?_)
    intro x
    obtain ⟨y,rfl⟩ := e.surj x
    have he : M.K k (M.K k⁻¹ y) = y := by
      change (M.K k * M.K k⁻¹) y = y
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    have hz : atVector M (M.K k⁻¹ y) u = 0 := mem.mp hu _
    change e.Q.d _ (simpleMap e y) = 0
    erw [← simpleMap_at e,← he,← M.covariance,hz,map_zero,map_zero]
  intro u hu
  apply mem.mpr
  intro x
  apply simpleMap_separates e hi
  intro k
  change simpleMap e (M.K k (atVector M x u)) = 0
  erw [M.covariance,simpleMap_at e]
  have hk : u ∈ Isometry.translate (Isometry.image s k) e.Q.ann :=
    (iInf_le (fun i ↦ Isometry.translate (Isometry.image s i) e.Q.ann) k) hu
  exact mem.mp ((Isometry.mem_translate _ _ _).mp hk) _

end BMSZ.AC.HC
