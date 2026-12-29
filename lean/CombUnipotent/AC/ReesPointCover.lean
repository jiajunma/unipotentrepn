import CombUnipotent.AC.OrbitFiniteCover
import CombUnipotent.AC.SliceAlgebra

/-! # Covering an invariant subset by the orbits of a finite set of points
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.AC.Orbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q)

theorem point_covers (T : Set (Affine.RingOf Q →ₐ[ℂ] ℂ)) (ht : T.Finite)
    (Z : Set (Affine.RingOf Q →ₐ[ℂ] ℂ)) (h : ∀ e, e ∈ Z ↔ ∃ x ∈ T, ∃ g : G, e = x.comp (Affine.action s g))
    (hu : ∀ x ∈ T, homogeneous (fun g ↦ Affine.action s g) (Set.range fun k ↦ x.comp (Affine.action s k))) :
  finiteCover (fun g ↦ Affine.action s g) Z := by
  classical
  let R : (Affine.RingOf Q →ₐ[ℂ] ℂ) → Set (Affine.RingOf Q →ₐ[ℂ] ℂ) :=
    fun x ↦ Set.range (fun k ↦ x.comp (Affine.action s k))
  let F := ht.toFinset.image R
  have hHom : ∀ S ∈ F, homogeneous (fun g ↦ Affine.action s g) S := by
    intro S hS
    change S ∈ ht.toFinset.image R at hS
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
    have hxT : x ∈ T := by simpa using hx
    change homogeneous (fun g ↦ Affine.action s g)
      (Set.range (fun k ↦ x.comp (Affine.action s k)))
    exact hu x hxT
  refine ⟨F,hHom,fun e ↦ ?_⟩
  rw [h]
  constructor
  · rintro ⟨x,hx,g,rfl⟩
    exact ⟨R x, Finset.mem_image.mpr ⟨x,ht.mem_toFinset.mpr hx,rfl⟩,g,rfl⟩
  rintro ⟨S,hS,he⟩
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨g,hg⟩ := he
  exact ⟨x,ht.mem_toFinset.mp hx,g,hg.symm⟩

end BMSZ.AC.Rees
