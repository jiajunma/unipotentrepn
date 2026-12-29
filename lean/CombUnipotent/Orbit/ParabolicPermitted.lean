import CombUnipotent.Orbit.ParabolicSmallRestriction

/-! # Every choice in JAMS (A.11) gives a maximal entry -/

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

variable {S S' : W →ₗ[ℂ] V} {F G L : Submodule ℂ V} {l : ℕ}

variable {P : Submodule ℂ (KernelQuotient C N)}
namespace WittData
variable (Z : WittData C D H) (hs : RowType C s 0) (hn : RealElement C N)
  (hu : finrank ℂ U < finrank ℂ (ker N)) (R : Reduction C N)

variable (p : Gr R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U))

/-- The two conditions on the actual adjoint in (A.11), with J-linearity. -/
def Permitted (N : Module.End ℂ V) (L F G : Submodule ℂ V) (S : W →ₗ[ℂ] V) :=
  Intertwines Z.right C.J S ∧
  C.B.orthogonal L ⊔ F ≤ ker (Z.starEntry S) ∧
  Function.Bijective ((Z.starEntry S).domRestrict (radical C.B (ker N) ⊔ G))

theorem permitted_conditions :
    Z.Permitted N L F G S ↔
      Intertwines Z.right C.J S ∧ range S ≤ L ∧ F ≤ ker (Z.adjointEquiv.symm S) ∧
        Function.Bijective ((Z.adjointEquiv.symm S).domRestrict (radical C.B (ker N) ⊔ G)) := by
  let A := Z.adjointEquiv.symm S
  let Y := radical C.B (ker N) ⊔ G
  have hk : ker (Z.starEntry S) = ker A := by ext; simp [starEntry,A]
  have hb : Function.Bijective ((Z.starEntry S).domRestrict Y) ↔
      Function.Bijective (A.domRestrict Y) := by
    change Function.Bijective ((Neg.neg : U → U) ∘ (A.domRestrict Y)) ↔ _
    refine ⟨fun h ↦ ?_,fun h ↦ neg_involutive.bijective.comp h⟩
    have hi : Function.Bijective (Neg.neg : U → U) := neg_involutive.bijective
    simpa only [Function.comp_def,neg_neg] using hi.comp h
  rw [Permitted,hk,hb,sup_le_iff,Z.leading_slice_iff,and_assoc]

include Z hs hn hu

theorem permitted_iff (h : PlaneDecomposition C N p.val F G) :
    Z.Permitted N L F G S ↔
      Z.IsMaximal N s S ∧ range S ≤ L ∧ Z.leadingKernel N S = F := by
  rw [Z.permitted_conditions,h.restriction]
  constructor
  · rintro ⟨hS,hl,ha,hk⟩
    refine ⟨⟨hS,Or.inr ⟨ha,Submodule.disjoint_def.mpr ?_,?_⟩⟩,hl,hk⟩
    · intro x hx hy
      exact Submodule.disjoint_def.mp h.disjoint x hy (by rw [← hk];exact ⟨hy.1,hx⟩)
    · rw [hk]
      exact (h.regular hs hn R p.prop).regular
  · rintro ⟨⟨hS,hm⟩,hl,hk⟩
    exact ⟨hS,hl,((maxLeading_small hu).mp hm).1,hk⟩

theorem permitted_exists (hL : Slice C N L) (h : PlaneDecomposition C N p.val F G) :
    ∃ S, Z.Permitted N L F G S := by
  obtain ⟨S,hS⟩ := Z.prescribed_leading hs hn hu hL (h.regular hs hn R p.prop) h.le h.disjoint
  exact ⟨S,(Z.permitted_iff hs hn hu R p h).mpr hS⟩

theorem permitted_plane (h : PlaneDecomposition C N p.val F G)
    (hS : Z.Permitted N L F G S) :
    Z.IsMaximal N s S ∧ range S ≤ L ∧ Z.leadingPlane N S = p.val := by
  obtain ⟨hm,hl,hk⟩ := (Z.permitted_iff hs hn hu R p h).mp hS
  exact ⟨hm,hl,by rw [leadingPlane,hk,h.image]⟩

end WittData
end BMSZ.Orbit.Parabolic
