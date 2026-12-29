import CombUnipotent.Orbit.ParabolicLeadingQuotient

/-! # Stable decompositions lifting a plane in JAMS (A.10) -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {N : Module.End ℂ V} {F G : Submodule ℂ V} {s : Kind}

/-- The ordered summands F, G in (A.10), with the image of F prescribed. -/
structure PlaneDecomposition (C : ClassicalSpace V) (N : Module.End ℂ V)
    (P : Submodule ℂ (KernelQuotient C N)) (F G : Submodule ℂ V) : Prop where
  first : Hermitian.Stable C.J F
  second : Hermitian.Stable C.J G
  disjoint : Disjoint (radical C.B (ker N)) F
  independent : Disjoint (radical C.B (ker N) ⊔ F) G
  cover : (radical C.B (ker N) ⊔ F) ⊔ G = ker N
  image : kernelImage C N F = P

namespace PlaneDecomposition
variable {P : Submodule ℂ (KernelQuotient C N)} (h : PlaneDecomposition C N P F G)

include h

theorem span : F ⊔ (radical C.B (ker N) ⊔ G) = ker N := by
  rw [← sup_assoc,sup_comm F,h.cover]

theorem separate : Disjoint F (radical C.B (ker N) ⊔ G) := by
  apply Submodule.disjoint_def.mpr
  intro v hv hw
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  have hz := Submodule.disjoint_def.mp h.independent y (by
    simpa using (radical C.B (ker N) ⊔ F).sub_mem
      (Submodule.mem_sup_right hv) (Submodule.mem_sup_left hx)) hy
  rw [hz,add_zero] at hv ⊢
  exact Submodule.disjoint_def.mp h.disjoint _ hx hv

theorem le : F ≤ ker N := h.span ▸ le_sup_left

variable [FiniteDimensional ℂ V] (hs : RowType C s 0) (hn : RealElement C N) (R : Reduction C N)
include hs hn
theorem regular {d : ℕ} (hp : RegularPlane R.space (orthogonal s) d P) :
    RegularPlane C (orthogonal s) d F := by
  obtain ⟨u,hu⟩ := R.section_containing hn h.first h.le h.disjoint
  simpa only [← h.image,u.recover hu] using u.lift_plane hs hp

omit h in
theorem exists_decomposition {d : ℕ} (hp : RegularPlane R.space (orthogonal s) d P) :
    ∃ F G, PlaneDecomposition C N P F G := by
  obtain ⟨B,hb⟩ := Jordan.real_head hn 0
  let u := R.splitting (KernelComplement.of_head hb)
  have hf := (u.lift_plane hs hp).stable
  obtain ⟨_,hj⟩ := square_exists C
  obtain ⟨G,_,hg,hd,he⟩ := hj.relative_complement (kernel_stable hn)
    ((radical_stable hn).sup hf) (sup_le inf_le_left (u.lift_le _))
  exact ⟨_,G,hf,hg,u.lift_disjoint _,hd,he,u.image_lift _⟩

end PlaneDecomposition
end BMSZ.Orbit.Parabolic
