import CombUnipotent.Analysis.StarGenerationTransfer

/-! # Graded quotients through compact finite vectors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual
open Module Orbit Orbit.SYD Moment
open scoped Classical

variable {V K D I : Type*} [AddCommGroup V] [Module ℂ V]
  [Group K] [Group D] [Fintype I] {P : Paths V D I} {i : K →* D}
  {X Y : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {t : D → X →L[ℂ] X} {r : D →* (Y →L[ℂ] Y)}
  {p : X →L[ℂ] Y}

/-- A quotient on compact finite vectors suffices for a surjection on
graded modules. No closed range is needed on the ambient spaces. -/
theorem graded_onto_of_finite [SeparatingDual ℂ Y] {F : Layers V X}
    (hf : Layers.Good P i t F) (b : Differential P r)
    (he : ∀ g x, p (t g x) = r g (p x))
    (hfin : ∀ y, FiniteOrbit i r y → ∃ x, FiniteOrbit i t x ∧ p x = y) :
    ∃ G : Layers V Y, Layers.Good P i r G ∧ ∃ q : F.Gr →ₗ[Poly V] G.Gr, Function.Surjective q := by
  obtain ⟨d,hd⟩ := hf.differential
  have hb (c x) : p.toLinearMap (F.act c x) = b.act c (p.toLinearMap x) := by
    rw [← hd]
    exact d.intertwines_act p he b c x
  have := hf.good
  refine ⟨F.image _ _ hb, ?_, _, F.onto_image _ _ hb⟩
  refine ⟨fun y ↦ by rw [map_one]; rfl,fun g l y ↦ by rw [map_mul]; rfl,
    ⟨b,rfl⟩,?_,?_,?_,F.image_finite _ _ hb⟩
  · rintro n k _ ⟨x,hx,rfl⟩
    exact ⟨_,hf.stable n k x hx,he _ _⟩
  · intro n
    have := hf.finite n
    change FiniteDimensional ℂ ((F.space n).map p.toLinearMap)
    infer_instance
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hfin y hy
  obtain ⟨n,hn⟩ := hf.exhaustive x hx
  exact ⟨n,x,hn,rfl⟩

end BMSZ.Theory.LeviExtension
