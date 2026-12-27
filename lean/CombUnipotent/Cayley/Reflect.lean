import CombUnipotent.Cayley.Involutions

/-! # Both involutions preserve intertwiners of compatible homomorphisms -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Normal

variable {C : ClassicalSpace V} (t : Normal C)

variable {s t : Normal C} {u v : Module.End ℂ V}
open Reflection

theorem Matches.j_map (h : Matches s t u) : Matches s t (j C u) := by
  intro a x
  obtain ⟨y,rfl⟩ := C.J_surjective x
  have hh : Sl.bar (Sl.bar a) = a := by apply Sl.ext3 <;> simp [Sl.bar,Sl.mat]
  rw [on_J,← hh,← t.real,← s.real,on_J,h]

theorem Matches.l_map (h : Matches s t u) : Matches s t (l C u) := by
  intro a x
  obtain ⟨y,rfl⟩ := onto C x
  have hh : Sl.theta (Sl.theta a) = a := by apply Sl.ext3 <;> simp [Sl.theta,Sl.mat]
  rw [on_L,← hh,← t.cartan,← s.cartan,on_L,h]

theorem Matches.add (h : Matches s t u) (hv : Matches s t v) : Matches s t (u+v) := by
  intro a x
  rw [LinearMap.add_apply,map_add,h,hv,LinearMap.add_apply]

theorem j_range (h : u ∈ range (delta s.E t.E)) : j C u ∈ range (delta s.E t.E) := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨j C a,?_⟩
  ext x
  obtain ⟨y,rfl⟩ := C.J_surjective x
  simp only [delta_apply,LinearMap.sub_apply,mul_apply_eq_comp,on_J,map_sub]
  rw [t.e.real,← s.e.real,on_J]

theorem antix (x : V) : C.L (t.X x) = -t.X (C.L x) := by
  rw [← t.map_X,t.cartan,Sl.theta_X,map_neg,LinearMap.neg_apply]

theorem l_range (h : u ∈ range (delta s.X t.X)) : l C u ∈ range (delta s.X t.X) := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨-l C a,?_⟩
  ext x
  obtain ⟨y,rfl⟩ := onto C x
  rw [on_L,map_neg,LinearMap.neg_apply]
  simp only [delta_apply,LinearMap.sub_apply,mul_apply_eq_comp,on_L,map_sub,t.antix]
  rw [← neg_neg (s.X (C.L y)),← s.antix,map_neg,on_L]
  abel

end Normal

end BMSZ.Cayley
