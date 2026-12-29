import CombUnipotent.Orbit.ParabolicMaximal

/-! # Relative openness of every maximal leading orbit, JAMS A.4(a) -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {L : Submodule ℂ V} {X : Module.End ℂ (U × V × W)} {l : ℕ}

namespace WittData
variable (Z : WittData C D H) (hs : RowType C s 0) (hn : RealElement C N)
include Z hs hn

/-- The orbit of the projected point is the projection of a single orbit,
even if a different corner was used to witness leading equivalence. -/
theorem leading_orbit_image (hx : X ∈ fibre C D H N) :
    project U V W '' {Y | SameOrbit C H N X Y} =
      {S | Z.SameLeading N (project U V W X) S} := by
  ext S
  constructor
  · rintro ⟨Y,hy,rfl⟩
    have hf := Z.same_fibre hx hy
    obtain ⟨hx,A,T,rfl⟩ := hx
    obtain ⟨hf,B,R,rfl⟩ := hf
    simp only [Set.mem_ofPred_eq,SameLeading,project_assemble,← Z.adjoint_apply,
      LinearEquiv.symm_apply_apply]
    exact ⟨T,R,hx,hf,hy⟩
  · obtain ⟨hx,A,T,rfl⟩ := hx
    intro h
    simp only [Set.mem_ofPred_eq,SameLeading,project_assemble,← Z.adjoint_apply,
      LinearEquiv.symm_apply_apply] at h
    have ha := (Z.raw hx).1
    have hb := (Z.raw h.choose_spec.choose_spec.2.1).1
    obtain ⟨g,hg,hf⟩ := (Z.leading_iff hs hn ha hb).mp h
    obtain ⟨R,hr⟩ := Z.move_leading hs hn ha hb hg hf T
    exact ⟨_,(Z.over_iff_same ⟨hx,A,T,rfl⟩ ⟨hr.real hx,_,R,rfl⟩).mp hr,Z.section_right N R S⟩

variable (he : N^l = 0) (hk : 0 < finrank ℂ U)
  (hb : finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U)
include he hk hb

theorem leading_image (hL : Slice C N L) :
    project U V W '' RegularLocus C D H N s L = {S | Z.IsMaximal N s S} := by
  ext S
  constructor
  · rintro ⟨X,hx,rfl⟩
    obtain ⟨hf,hr⟩ := (Z.regular_locus_iff hs hn hL).mp hx
    refine ⟨Z.project_real hf,?_⟩
    obtain ⟨hf,A,T,rfl⟩ := hf
    rw [project_assemble,← Z.adjoint_apply,Z.adjointEquiv.symm_apply_apply]
    exact Z.sharp_leading hs hn hf hr
  · rintro ⟨hS,hm⟩
    obtain ⟨T,ht,hr⟩ := Z.has_corner hs hn he hk hb (Z.adjoint_real hs hS) hm
    exact ⟨_,(Z.regular_locus_iff hs hn hL).mpr ⟨⟨ht,_,T,rfl⟩,hr⟩,Z.section_right N T S⟩

theorem prop_A_4_a :
    Euclidean.OpenIn {S | Intertwines Z.right C.J S} {S | Z.IsMaximal N s S} ∧
    Euclidean.DenseIn {S | Intertwines Z.right C.J S} {S | Z.IsMaximal N s S} ∧
    ∀ S, Z.IsMaximal N s S →
      Euclidean.OpenIn {B | Intertwines Z.right C.J B} {B | Z.SameLeading N S B} := by
  obtain ⟨L,hL⟩ := hn.slice hs
  obtain ⟨ho,hd,hr,_⟩ := Z.prop_A_5 hs hn he hk hb hL
  have hi := Z.leading_image hs hn he hk hb hL
  refine ⟨hi ▸ Z.project_open hs hn ho,hi ▸ Z.project_dense hs hn hd,fun S hS ↦ ?_⟩
  obtain ⟨X,hx,rfl⟩ := show S ∈ project U V W '' RegularLocus C D H N s L by rwa [hi]
  rw [← Z.leading_orbit_image hs hn hx.1]
  exact Z.project_open hs hn (hr X hx)

/-- The assertion following (A.7) holds for every stable complement. -/
theorem meets_slice (hL : Slice C N L) {S} (hS : Z.IsMaximal N s S) :
    ∃ B, Z.IsMaximal N s B ∧ range B ≤ L ∧ Z.SameLeading N S B := by
  obtain ⟨X,hx,rfl⟩ := show S ∈ project U V W '' RegularLocus C D H N s L by
    rwa [Z.leading_image hs hn he hk hb hL]
  obtain ⟨hf,A,T,hy,hd,ha,_,h⟩ := hx
  have hg := (Z.over_iff_same hf ⟨hy,A,T,rfl⟩).mp h
  refine ⟨offDiagonal C D A,⟨Z.off_real (Z.raw hy).1,?_⟩,hd,?_⟩
  · rwa [← Z.adjoint_apply,Z.adjointEquiv.symm_apply_apply]
  · suffices offDiagonal C D A ∈ project U V W '' {Y | SameOrbit C H N X Y} by
      rwa [Z.leading_orbit_image hs hn hf] at this
    exact ⟨_,hg,project_assemble T⟩

end WittData
end BMSZ.Orbit.Parabolic
