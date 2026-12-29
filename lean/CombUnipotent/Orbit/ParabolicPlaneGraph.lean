import CombUnipotent.Orbit.ParabolicSmallCorner

/-! # Independence of all choices in the construction of JAMS A.7 -/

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

variable {p q : Gr R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U)}
  {X Y : Module.End ℂ (U × V × W)}

/-- Allow any slice, any splitting (A.10) and any real entry satisfying (A.11). -/
def PlaneGraph (N : Module.End ℂ V) (P : Submodule ℂ (KernelQuotient C N))
    (X : Module.End ℂ (U × V × W)) :=
  ∃ L F G S, Slice C N L ∧ PlaneDecomposition C N P F G ∧ Z.Permitted N L F G S ∧
    RealOrbit H (Z.sectionAt N 0 S) X

include Z hs hn hu

theorem plane_graph_iff (hx : Z.PlaneGraph N p.val X) (hy : Z.PlaneGraph N q.val Y) :
    (planeOrbits R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U)).r p q ↔
      RealOrbit H X Y := by
  obtain ⟨L,F,G,S,_,hf,hS,he⟩ := hx
  obtain ⟨L',F',G',S',hl',hg,hS',he'⟩ := hy
  obtain ⟨hm,_,hp⟩ := Z.permitted_plane hs hn hu R p hf hS
  obtain ⟨hm',hl,hq⟩ := Z.permitted_plane hs hn hu R q hg hS'
  have hz := Z.zero_corner_iff hs hn hu (hl'.compl.disjoint.mono_right hl) hm'
    (Z.real_leading hn (Z.adjoint_real hs hm.1))
  have hk := Z.same_leading_small hs hn hu R hm hm'
  rw [hp,hq] at hk
  exact (hk.symm.trans hz.symm).trans
    ⟨fun g ↦ (he.symm.trans g).trans he',fun g ↦ (he.trans g).trans he'.symm⟩

theorem plane_independent {L' F' G' : Submodule ℂ V}
    (hL : Slice C N L) (h : PlaneDecomposition C N p.val F G) (hS : Z.Permitted N L F G S)
    (hL' : Slice C N L') (h' : PlaneDecomposition C N p.val F' G')
    (hS' : Z.Permitted N L' F' G' S') :
    RealOrbit H (Z.sectionAt N 0 S) (Z.sectionAt N 0 S') := by
  exact (Z.plane_graph_iff hs hn hu R (p := p) (q := p)
    ⟨_,_,_,_,hL,h,hS,.refl _ _⟩ ⟨_,_,_,_,hL',h',hS',.refl _ _⟩).mp
      ((planeOrbits _ _ _).refl _)

theorem permitted_index (hL : Slice C N L) (h : PlaneDecomposition C N p.val F G)
    (hS : Z.Permitted N L F G S) :
    orbitIndex H (Z.sectionAt N 0 S) (axis U V W) =
      if H.ε = -1 ∧ Odd (finrank ℂ (ker N) - finrank ℂ U) then 2 else 1 := by
  obtain ⟨hm,hl,_⟩ := Z.permitted_plane hs hn hu R p h hS
  exact Z.small_index hs hn hu (hL.compl.disjoint.mono_right hl) hm

end WittData
end BMSZ.Orbit.Parabolic
