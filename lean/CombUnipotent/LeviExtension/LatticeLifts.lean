import CombUnipotent.LeviExtension.LiftAxes

/-! # The two axis identifications from lifts of the finite compact generators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

open Analysis.SectionTen.HarishChandra Columns Punctured CompactLift
namespace ParameterLattice

variable [Module Scalars X] [IsScalarTower ℂ Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  {L : ParameterLattice M} {F : ℕ → End ℂ Y} {D : Q.g → End Plane Y}
  {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)]
  {A : Submodule Plane Y} {r : ∀ j, ι j → ℕ}
  {π : ∀ j, Y →ₗ[Plane] (ι j → Plane)} {v : ∀ j, ι j → X}

omit [IsScalarTower ℂ Scalars X] [IsScalarTower ℂ Plane Y] in
theorem block_at_symbol (ha : CompactLift.Graded F A)
    (hf : ∀ j n y, π j (F n y) = piece (r j) n (π j y))
    (h0 : ∀ j, FullAt ![0,1] (A.map (π j)))
    (hm : ∀ j, ∀ y ∈ A, (∑ i, coeffMap (atFibre (π j y i)) • v j i) ∈ L.A)
    {x : X} (hx : ∃ j, x ∈ Submodule.span Scalars (Set.range (v j))) : L.HasBlock x := by
  obtain ⟨j,hj⟩ := hx
  have hg := block_graded (π j) (hf j) ha
  refine ⟨ι j,inferInstance,r j,_,v j,hg,
    (point_surjective symbol_coordinates hg).mp (h0 j),?_,hj⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hm j y hy

/-- Start at the semisimple point. The second unit point and the
identification on both punctured axes are conclusions. -/
theorem axes_of_lifts [FiniteDimensional ℂ V] (C : L.ConstantSections Scalars)
    (hs : ClassicalCover s) (hi : FiniteTypes L.fibre.K)
    (hc : ∀ (a : Scalars) x, x ∈ L.A → a • x ∈ L.A)
    (hz : ∀ x, L.z x = parameter • x) (hgen : (L.localAxis hc hz).Generated)
    (ha : CompactLift.Graded F A)
    (hf : ∀ j n y, π j (F n y) = piece (r j) n (π j y))
    (h0 : ∀ j, FullAt ![0,1] (A.map (π j)))
    (hm : ∀ j, ∀ y ∈ A, (∑ i, coeffMap (atFibre (π j y i)) • v j i) ∈ L.A)
    (hx : ∀ x, ∃ j, C.e x ∈ Submodule.span Scalars (Set.range (v j)))
    (e : Y →ₗ[ℂ] (X ⧸ L.z.range)) (he : Function.Surjective e)
    (hw : Submodule.span ℂ (homogeneous F) = ⊤)
    (hp : ∀ i : Fin 2, Raises F (fun y ↦ (MvPolynomial.X i : Plane) • y))
    (hd : ∀ a, Raises F (D a)) (hd' : ∀ a y, e (D a y) = L.fibre.D a (e y))
    (c : ∀ j, (X ⧸ L.z.range) →ₗ[ℂ] (ι j → ℂ)) (hC : ∀ j, Function.Surjective (c j))
    (hπ : ∀ j y i, MvPolynomial.eval ![1,0] (π j y i) = c j (e y) i) :
    L.fibre.FiniteLength ∧ ∃ T : Finset Y, (T : Set Y) ⊆ homogeneous F ∧
      CompactLift.Graded F (enlarge A D T) ∧
      ((enlarge A D T).restrictScalars ℂ).map e = ⊤ ∧
      ∀ j, Both (π j) (enlarge A D T) := by
  obtain ⟨_,_,hl,U,_,hu,hg⟩ := finite_of_blocks hc hz C hs hi hgen
    (fun x ↦ block_at_symbol ha hf h0 hm (hx x))
  obtain ⟨T,ht,htop⟩ := enlarged_onto L.fibre A hw he hd' U hg
  have hb := graded_enlarge hp hd ha ht
  exact ⟨hl,T,ht,hb,htop,fun j ↦ block_axes ha hb htop (r j) (π j)
    (c j) (hC j) (hπ j) (hf j) (h0 j)⟩

end ParameterLattice
end BMSZ.Theory.LeviExtension
