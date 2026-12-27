import CombUnipotent.Theory.GoodPrimitiveIdeal

/-! # The actual support criterion at zero -/

noncomputable section

namespace BMSZ.Theory.GoodPrimitive
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodOrigin GoodFibre
open Annihilator
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X] [Nontrivial X]

section Finite

theorem orbitSpan {G : Type} [Group G] [Finite G] (t : G →* (X →L[ℂ] X))
    (hi : Analysis.Positive.Irreducible (fun g ↦ (t g).toLinearMap)) :
    FiniteDimensional ℂ X := by
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  let A := Submodule.span ℂ (Set.range fun g ↦ t g x)
  have : FiniteDimensional ℂ A := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hs (g : G) : A ≤ A.comap (t g).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    exact Submodule.subset_span (s := Set.range fun k ↦ t k x) ⟨g*h,by dsimp; rw [map_mul]; rfl⟩
  rcases hi A A.isClosed_of_finiteDimensional (fun g _ hy ↦ hs g hy) with he|he
  · have h : t 1 x ∈ A := Submodule.subset_span ⟨1,rfl⟩
    rw [he,map_one,Submodule.mem_bot] at h
    exact (hx h).elim
  exact Module.Finite.of_surjective A.subtype (fun y ↦ ⟨⟨y,Submodule.eq_top_iff'.mp he y⟩,rfl⟩)

end Finite

variable {S : Stage} (d : S.toClassicalGroup.CoverData) (hd : S.sig.dim ≤ 1)

include hd in
theorem filtration {W : Type} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [FiniteDimensional ℂ W] (t : S.G →* (W →L[ℂ] W)) :
    Layers.Good (S.native.paths d.finite) S.native.K.subtype (⇑t) (layers S.V W) := by
  refine ⟨fun x ↦ by rw [map_one]; rfl,fun g h x ↦ by rw [map_mul]; rfl,?_,?_,
    fun n ↦ inferInstance,fun x _ ↦ ⟨1,Submodule.mem_top⟩,GoodOrigin.finite _ _⟩
  · refine ⟨⟨fun _ ↦ 0,?_⟩,?_⟩
    · intro j x f
      simp only [path d hd,LinearMap.zero_apply,map_zero]
      exact hasDerivAt_const _ _
    · funext a
      simp [Moment.Differential.act,layers]
  · rintro (_|n) k z hz
    · rw [Layers.start,Submodule.mem_bot] at hz ⊢
      rw [hz,map_zero]
    · exact Submodule.mem_top

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X] in
theorem support (V : Type) [AddCommGroup V] [Module ℂ V] :
    Moment.point (0 : Module.End ℂ V) ∈ Module.support (Poly V) (layers V X).Gr := by
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  refine Module.mem_support_iff_exists_annihilator.mpr
    ⟨(identification V X).symm x,fun p hp ↦ RingHom.mem_ker.mpr ?_⟩
  have hz := (Submodule.mem_annihilator_span_singleton _ _).mp hp
  rw [GoodOrigin.scalar] at hz
  exact (smul_eq_zero.mp hz).resolve_right (by simpa using hx)

include hd in
theorem vogan (t : S.G →* (X →L[ℂ] X))
    (hi : Analysis.Positive.Irreducible (fun g ↦ (t g).toLinearMap))
    {ys : DualPart} (hc : HasColumns (0 : Module.End ℂ S.V) ys) :
    ∃ F : Layers S.V X, Layers.Good (S.native.paths d.finite) S.native.K.subtype (⇑t) F ∧
      ∃ j ∈ (Cycle.orbitRanks S.space ys).points, Moment.point ((Cycle.orbitRanks S.space ys).matrix j) ∈
        Module.support (Poly S.V) F.Gr := by
  have := finite d hd
  have := orbitSpan t hi
  let i := representative hd hc
  refine ⟨layers S.V X,filtration d hd t,i.val,i.prop,?_⟩
  rw [GoodFibre.zero hc i]
  exact support _

end BMSZ.Theory.GoodPrimitive
