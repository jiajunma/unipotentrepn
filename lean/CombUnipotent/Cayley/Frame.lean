import CombUnipotent.Cayley.Difference
import CombUnipotent.Cayley.Triple

/-! # Projection of an E-intertwiner to an intertwiner of skew triples -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A triple in the complex Lie algebra, in either basis of sl₂. -/
structure Frame (C : ClassicalSpace V) extends Action V where
  h : H ∈ C.g
  e : E ∈ C.g
  f : F ∈ C.g

namespace Frame

variable {C : ClassicalSpace V} {p q : Frame C}
  {u v : Module.End ℂ V}

structure Links (p q : Frame C) (u : Module.End ℂ V) : Prop where
  h : delta p.H q.H u = 0
  e : delta p.E q.E u = 0
  f : delta p.F q.F u = 0

theorem Links.comp {r : Frame C} (hv : Links q r v) (hu : Links p q u) : Links p r (v*u) where
  h := by rw [delta_comp _ q.H,hv.h,hu.h,zero_mul,mul_zero,zero_add]
  e := by rw [delta_comp _ q.E,hv.e,hu.e,zero_mul,mul_zero,zero_add]
  f := by rw [delta_comp _ q.F,hv.f,hu.f,zero_mul,mul_zero,zero_add]

theorem Links.add (hu : Links p q u) (hv : Links p q v) : Links p q (u+v) where
  h := by rw [map_add,hu.h,hv.h,zero_add]
  e := by rw [map_add,hu.e,hv.e,zero_add]
  f := by rw [map_add,hu.f,hv.f,zero_add]

theorem Links.id (p : Frame C) : Links p p 1 :=
  ⟨delta_one _,delta_one _,delta_one _⟩

variable [FiniteDimensional ℂ V]

theorem project (h : delta p.E q.E u = 0) :
    ∃ v, Links p q v ∧ u - v ∈ range (delta p.E q.E) := by
  obtain ⟨v,hh,he,hf,hr⟩ := (p.toAction.hom q.toAction).project h
  exact ⟨v,⟨hh,he,hf⟩,hr⟩

theorem Links.unique (hu : Links p q u) (hv : Links p q v)
    (h : u - v ∈ range (delta p.E q.E)) : u = v :=
  (p.toAction.hom q.toAction).unique hu.h hu.e hv.h hv.e h

end Frame

end BMSZ.Cayley
