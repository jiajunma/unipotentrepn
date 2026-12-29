import CombUnipotent.AC.DenseWitness
import CombUnipotent.AC.Boundary

/-! # Using one support point without a prescribed bounding shape -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}

variable [FiniteDimensional ℂ V] {xs ys : DualPart}

/-- Compare all powers of a representative. The occurrence hypothesis
is needed only for the proposed bound. -/
theorem smaller_closure (hx : (shape Q xs).Nonempty) {x : Module.End ℂ V}
    (hy : x ∈ shape Q ys) (he : x ∈ shapeClosure Q xs) :
    shapeClosure Q ys ⊆ shapeClosure Q xs := by
  intro y h
  obtain ⟨hg,hr⟩ := closure_rank Q ys h
  refine closure_order Q xs hx ⟨hg,fun n ↦ ?_⟩
  exact (hr n).trans ((hy.2 n).symm.le.trans ((closure_rank Q xs he).2 n))

theorem simple_bound (h : DenseWitness s) (hs : ClassicalCover s)
    (hx : (shape Q xs).Nonempty) (hi : M.Irreducible)
    {F : Layers V X} (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (direction Q u))
    {n : ℕ} (hp : power F.Gr (sliceIdeal Q xs) n = ⊥) : M.bounded xs := by
  obtain ⟨x,hsup,ys,hy,hb⟩ := h hs X M hi F hF ha
  exact hb.trans (Set.image_mono (smaller_closure hx hy (Symbols.support_of_power hp hsup)))

end BMSZ.AC.HC
