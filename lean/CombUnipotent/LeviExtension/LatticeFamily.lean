import CombUnipotent.LeviExtension.LiftOrbits
import CombUnipotent.LeviExtension.LiftLieSpan
import CombUnipotent.LeviExtension.LatticeLifts

/-! # The enlarged family over the scaled Lie algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
open Analysis.SectionTen.HarishChandra Columns Punctured CompactLift

namespace CompactLift

variable {Y J : Type} [AddCommGroup Y] [Module Plane Y] {A : Submodule Plane Y}
  {D : J → End Plane Y} {T S : Finset Y}

theorem enlarge_mono (h : T ⊆ S) : enlarge A D T ≤ enlarge A D S :=
  enlarge_le original_le (fun _ hx ↦ lifts_mem (h hx)) enlarged_stable

theorem evaluation_mono [Module ℂ Y] [IsScalarTower ℂ Plane Y]
    {e : Y →ₗ[ℂ] X} (h : T ⊆ S)
    (he : ((enlarge A D T).restrictScalars ℂ).map e = ⊤) :
    ((enlarge A D S).restrictScalars ℂ).map e = ⊤ := by
  exact top_unique (he.ge.trans (Submodule.map_mono
    (show (enlarge A D T).restrictScalars ℂ ≤ (enlarge A D S).restrictScalars ℂ from
      fun _ hx ↦ enlarge_mono h hx)))

end CompactLift

namespace ParameterLattice
variable [Module Scalars X] [IsScalarTower ℂ Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  {L : ParameterLattice M} {F : ℕ → End ℂ Y} {D : Q.g →ₗ[ℂ] End Plane Y}
  {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)]
  {A : Submodule Plane Y} {r : ∀ j, ι j → ℕ}
  {π : ∀ j, Y →ₗ[Plane] (ι j → Plane)} {v : ∀ j, ι j → X}

/-- One finite enlargement works simultaneously for the two punctured
axes and the action of the scaled Lie algebra with the full compact group. -/
theorem finite_family_of_lifts [FiniteDimensional ℂ V] (C : L.ConstantSections Scalars)
    (ρ : G →* End Plane Y) (hfin : ∀ x, Module.Finite ℂ (translates ρ x))
    (hk : ∀ k n x, F n (ρ k x) = ρ k (F n x))
    (hcov : ∀ k z, ∃ w, ∀ y, ρ k (D z y) = D w (ρ k y))
    (hbr : ∀ x y, ∃ z, D x * D y - D y * D x = scalar Y t * D z)
    (S : Finset Y) (hS : A = enlarge ⊥ D S) (hA : Stable ρ A)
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
      Stable ρ (enlarge A D T) ∧
      (∀ P : Y → Y, (∀ y, P y ∈ translates ρ y) → ∀ y ∈ enlarge A D T, P y ∈ enlarge A D T) ∧
      Module.Finite (part D) (overPart D (enlarged_stable (A := A) (D := D) (T := T))) ∧
      IsNoetherian (part D) (overPart D (enlarged_stable (A := A) (D := D) (T := T))) ∧
      ∀ j, Both (π j) (enlarge A D T) := by
  obtain ⟨hl,T,hT,_,htop,_⟩ :=
    axes_of_lifts C hs hi hc hz hgen ha hf h0 hm hx e he hw hp hd hd' c hC hπ
  obtain ⟨T',hlt,hTh,hTk⟩ := compact_lifts hfin hk T hT
  have hE := evaluation_mono hlt htop
  have hG := graded_enlarge hp hd ha hTh
  have hstable := compact_enlargement hA hcov hTk
  refine ⟨hl,T',hTh,hG,hE,hstable,projection_stable hstable,?_,?_,
    fun j ↦ block_axes ha hG hE (r j) (π j) (c j) (hC j) (hπ j) (hf j) (h0 j)⟩
  · subst A
    exact enlarged_finite D S T'
  · subst A
    exact enlarged_noetherian D hbr S T'

end ParameterLattice
end BMSZ.Theory.LeviExtension
