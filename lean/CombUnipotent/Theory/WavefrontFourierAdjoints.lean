import CombUnipotent.Theory.WavefrontFourierAxes

/-! # Adjoints of the Witt projections and the Cartan involution -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (hp : Isotropic C P)

theorem adjoint_first (x y : V) :
    C.B (firstAxis hp x) y = C.B x (lastAxis hp y) := by
  obtain ⟨x,rfl⟩ := hp.coordinates.surjective x
  obtain ⟨y,rfl⟩ := hp.coordinates.surjective y
  have hx : hp.coordinates (x.1,0,0) = x.1 := by simp [coordinates_apply]
  have hy : hp.coordinates (0,0,y.2.2) = y.2.2 := by simp [coordinates_apply]
  rw [firstAxis_coord,lastAxis_coord,← hx,← hy,hp.bilinear,hp.bilinear]
  simp [Parabolic.witt]

theorem adjoint_last (x y : V) :
    C.B (lastAxis hp x) y = C.B x (firstAxis hp y) := by
  rw [C.B_swap y,C.B_swap (firstAxis hp y),adjoint_first]

theorem adjoint_middle (x y : V) :
    C.B (middleAxis hp x) y = C.B x (middleAxis hp y) := by
  obtain ⟨x,rfl⟩ := hp.coordinates.surjective x
  obtain ⟨y,rfl⟩ := hp.coordinates.surjective y
  have hx : hp.coordinates (0,x.2.1,0) = x.2.1 := by simp [coordinates_apply]
  have hy : hp.coordinates (0,y.2.1,0) = y.2.1 := by simp [coordinates_apply]
  rw [middleAxis_coord,middleAxis_coord,← hx,← hy,hp.bilinear,hp.bilinear]
  simp [Parabolic.witt]

theorem axis_L (x : Blocks C P) :
    ∃ y : Blocks C P, C.L (hp.coordinates x) = hp.coordinates y ∧
      y.1.val = C.L x.2.2 ∧ y.2.1.val = C.L x.2.1 ∧ y.2.2.val = C.L x.1 := by
  have h : C.L x.2.2 ∈ P := by
    obtain ⟨v,hv,he⟩ := x.2.2.prop
    rw [← he,C.L_sq]
    exact P.smul_mem _ hv
  refine ⟨(⟨_,h⟩,⟨_,hp.adapted.cartan _ x.2.1.prop⟩,⟨_,⟨_,x.1.prop,rfl⟩⟩),?_,rfl,rfl,rfl⟩
  simp only [coordinates_apply,map_add]
  abel

variable (C) in
omit [FiniteDimensional ℂ V] in
theorem L_onto : Function.Surjective C.L := by
  intro x
  exact ⟨C.d • C.L x,by rw [map_smul,C.L_sq,smul_smul,C.d_sq,one_smul]⟩

theorem theta_first : C.theta (firstAxis hp) = lastAxis hp := by
  ext x
  obtain ⟨y,rfl⟩ := L_onto C x
  obtain ⟨y,rfl⟩ := hp.coordinates.surjective y
  obtain ⟨z,hz,_,_,he⟩ := axis_L hp y
  rw [C.theta_L,hz,firstAxis_coord,lastAxis_coord,he]

theorem theta_middle : C.theta (middleAxis hp) = middleAxis hp := by
  ext x
  obtain ⟨y,rfl⟩ := L_onto C x
  obtain ⟨y,rfl⟩ := hp.coordinates.surjective y
  obtain ⟨z,hz,_,he,_⟩ := axis_L hp y
  rw [C.theta_L,hz,middleAxis_coord,middleAxis_coord,he]

theorem theta_last : C.theta (lastAxis hp) = firstAxis hp := by
  rw [← theta_first,C.theta_sq]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
