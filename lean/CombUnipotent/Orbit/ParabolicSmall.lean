import CombUnipotent.Orbit.ParabolicPlaneGraph

/-! # The inverse from the regular Grassmannian in JAMS A.7(a) -/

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
variable (he : N^l = 0) (hk : 0 < finrank ℂ U)
  (hb : finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U)

include Z hs hn hu

theorem plane_choice (hL : Slice C N L)
    (p : Gr R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U)) :
    ∃ F G S, PlaneDecomposition C N p.val F G ∧ Z.Permitted N L F G S := by
  obtain ⟨F,G,h⟩ := PlaneDecomposition.exists_decomposition hs hn R p.prop
  obtain ⟨S,hS⟩ := Z.permitted_exists hs hn hu R p hL h
  exact ⟨F,G,S,h,hS⟩

include he hk hb

theorem permitted_induced (hL : Slice C N L) (h : PlaneDecomposition C N p.val F G)
    (hS : Z.Permitted N L F G S) : Z.sectionAt N 0 S ∈ Induced C D H N := by
  obtain ⟨hm,hl,_⟩ := Z.permitted_plane hs hn hu R p h hS
  have hw := Z.small_witt hs hn hu (hL.compl.disjoint.mono_right hl) hm
  exact (Z.induced_iff_sharp hs hn he hk hb ⟨hw.target,_,0,rfl⟩).mpr hw.sharp

theorem plane_surjective (X : Induced C D H N) :
    ∃ p : Gr R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U),
      Z.PlaneGraph N p.val X.val := by
  obtain ⟨A,T,hx,hr,hg⟩ := Z.induced_meets hs hn he hk hb X.prop
  have hm : Z.IsMaximal N s (Z.adjointEquiv A) :=
    ⟨Z.off_real (Z.raw hx).1,by rw [Z.adjointEquiv.symm_apply_apply];exact Z.sharp_leading hs hn hx hr⟩
  let p := Z.planeMap R hs hn hu ⟨_,hm⟩
  obtain ⟨L,hL⟩ := hn.slice hs
  obtain ⟨F,G,S,h,hS⟩ := Z.plane_choice hs hn hu R hL p
  obtain ⟨hm',hl,hp⟩ := Z.permitted_plane hs hn hu R p h hS
  have ho := (Z.same_leading_small hs hn hu R hm hm').mpr
    ⟨_,Preserves.refl _,(Submodule.map_id _).trans hp.symm⟩
  rw [SameLeading,Z.adjointEquiv.symm_apply_apply] at ho
  have hz := (Z.zero_corner_iff hs hn hu (hL.compl.disjoint.mono_right hl) hm' hx).mpr ho
  exact ⟨p,L,F,G,S,hL,h,hS,hz.symm.trans hg⟩

/-- All ambient induced orbits, with the prescribed values for every choice in (A.10)–(A.11). -/
theorem prop_A_7_a :
    ∃! e : Quotient (planeOrbits R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U)) ≃
        Quotient (inducedOrbits C D H N),
      ∀ p (X : Induced C D H N), Z.PlaneGraph N p.val X.val →
        e (Quotient.mk _ p) = Quotient.mk _ X := by
  refine quotient_of_relation _ _
    (fun (p : Gr R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U))
      (X : Induced C D H N) ↦ Z.PlaneGraph N p.val X.val) ?_
    (Z.plane_surjective hs hn hu R he hk hb) (fun _ _ _ _ ↦ Z.plane_graph_iff hs hn hu R)
  intro p
  obtain ⟨L,hL⟩ := hn.slice hs
  obtain ⟨F,G,S,h,hS⟩ := Z.plane_choice hs hn hu R hL p
  have hi := Z.permitted_induced hs hn hu R he hk hb (p := p) hL h hS
  exact ⟨⟨_,hi⟩,L,F,G,S,hL,h,hS,.refl _ _⟩

end WittData
end BMSZ.Orbit.Parabolic
