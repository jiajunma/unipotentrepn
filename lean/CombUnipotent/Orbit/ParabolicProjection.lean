import CombUnipotent.Orbit.ParabolicOffDiagonal
import CombUnipotent.Orbit.OpenTransport

/-!
# The Euclidean quotient by corner translations in Appendix A

Project a block to S. The projection is continuous linear. Through each
point of the real fibre there is a continuous section with constant
corner, hence this projection is relatively open.
-/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

open Topology Filter
variable {X : Module.End ℂ (U × V × W)} {S : W →ₗ[ℂ] V}

def project (U V W : Type*) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] :
    Module.End ℂ (U × V × W) →ₗ[ℂ] (W →ₗ[ℂ] V) where
  toFun X := fst ℂ V W ∘ₗ snd ℂ U (V × W) ∘ₗ X ∘ₗ inr ℂ U (V × W) ∘ₗ inr ℂ V W
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional ℂ V]

theorem project_assemble (T : W →ₗ[ℂ] U) :
    project U V W (assemble C D N A T).block = offDiagonal C D A := by
  ext w
  change N 0 + offDiagonal C D A w = _
  rw [map_zero,zero_add]

namespace WittData
variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] (Z : WittData C D H)
variable {B : Set (Module.End ℂ (U × V × W))}

def sectionAt (N : Module.End ℂ V) (T : W →ₗ[ℂ] U) (S : W →ₗ[ℂ] V) :=
  (assemble C D N (Z.adjointEquiv.symm S) T).block

theorem section_right (N : Module.End ℂ V) (T : W →ₗ[ℂ] U) (S : W →ₗ[ℂ] V) :
    project U V W (Z.sectionAt N T S) = S := by
  rw [sectionAt,project_assemble,Z.adjoint_inverse]

theorem section_self (N : Module.End ℂ V) (T : W →ₗ[ℂ] U) (A : V →ₗ[ℂ] U) :
    Z.sectionAt N T (offDiagonal C D A) = (assemble C D N A T).block := by
  rw [sectionAt,← Z.adjoint_apply,Z.adjointEquiv.symm_apply_apply]

theorem section_continuous (N : Module.End ℂ V) (T : W →ₗ[ℂ] U) :
    Continuous[Euclidean.topology _, Euclidean.topology _] (Z.sectionAt N T) := by
  let M : (W →ₗ[ℂ] V) →ₗ[ℂ] Module.End ℂ (U × V × W) := {
    toFun := Z.sectionAt 0 0
    map_add' := by
      intro S R
      ext x <;> simp [sectionAt,assemble,← Z.adjoint_apply]
    map_smul' := by
      intro c S
      ext x <;> simp [sectionAt,assemble,← Z.adjoint_apply] }
  have he (S) : Z.sectionAt N T S = (assemble C D N 0 T).block + M S := by
    change _ = _ + Z.sectionAt 0 0 S
    ext x <;> simp [sectionAt,assemble,Z.adjoint_inverse,
      show offDiagonal C D (0 : V →ₗ[ℂ] U) = 0 by rw [← Z.adjoint_apply,map_zero],add_comm]
  let := Euclidean.topology (W →ₗ[ℂ] V)
  apply Euclidean.of_coordinates
  intro l
  simp_rw [he,map_add]
  exact continuous_const.add (Euclidean.coordinate (l.comp M))

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem project_real (hx : X ∈ fibre C D H N) : Intertwines Z.right C.J (project U V W X) := by
  obtain ⟨hx,A,T,rfl⟩ := hx
  rw [project_assemble]
  exact Z.off_real (Z.raw hx).1

theorem section_fibre (hs : RowType C s 0) (hn : RealElement C N)
    (hx : RealElement H (assemble C D N A T).block) (hS : Intertwines Z.right C.J S) :
    Z.sectionAt N T S ∈ fibre C D H N :=
  ⟨Z.real_assemble hn (Z.adjoint_real hs hS) (Z.raw hx).2.1 (Z.raw hx).2.2,_,T,rfl⟩

theorem project_onto (hs : RowType C s 0) (hn : RealElement C N) :
    (project U V W) '' fibre C D H N = {S | Intertwines Z.right C.J S} := by
  ext S
  constructor
  · rintro ⟨X,hx,rfl⟩
    exact Z.project_real hx
  · intro hS
    exact ⟨Z.sectionAt N 0 S,⟨Z.real_leading hn (Z.adjoint_real hs hS),_,0,rfl⟩,Z.section_right _ _ _⟩

theorem project_open (hs : RowType C s 0) (hn : RealElement C N)
    (ho : Euclidean.OpenIn (fibre C D H N) B) :
    Euclidean.OpenIn {S | Intertwines Z.right C.J S} (project U V W '' B) := by
  obtain ⟨R,hR,rfl⟩ := ho
  refine Euclidean.openIn_of_near ?_ ?_
  · rintro _ ⟨X,hx,rfl⟩
    exact Z.project_real hx.1
  rintro _ ⟨X,⟨⟨hx,A,T,rfl⟩,hX⟩,rfl⟩
  rw [project_assemble]
  let := Euclidean.topology (W →ₗ[ℂ] V)
  let := Euclidean.topology (Module.End ℂ (U × V × W))
  have h₀ : Z.sectionAt N T (offDiagonal C D A) ∈ R := by rwa [Z.section_self]
  have h₁ : IsOpen R := hR
  have h₂ : Continuous (Z.sectionAt N T) := Z.section_continuous N T
  exact (h₂.continuousAt.eventually (h₁.eventually_mem h₀)).mono fun S hS hi ↦
      ⟨_,⟨Z.section_fibre hs hn hx hi,hS⟩,Z.section_right N T S⟩

theorem project_dense (hs : RowType C s 0) (hn : RealElement C N)
    (hd : Euclidean.DenseIn (fibre C D H N) B) :
    Euclidean.DenseIn {S | Intertwines Z.right C.J S} (project U V W '' B) := by
  rw [← Z.project_onto hs hn]
  let := Euclidean.topology (W →ₗ[ℂ] V)
  let := Euclidean.topology (Module.End ℂ (U × V × W))
  exact ⟨Set.image_mono hd.1,(Set.image_mono hd.2).trans
    (image_closure_subset_closure_image (Euclidean.continuous_linear (project U V W)))⟩

end WittData
end BMSZ.Orbit.Parabolic
