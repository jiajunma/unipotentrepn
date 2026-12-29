import CombUnipotent.Orbit.ParabolicKernelGraph

/-! # JAMS A.6(a) as an equivalence of the two orbit sets -/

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
variable {S : W →ₗ[ℂ] V} {L : Submodule ℂ W} {X Y : Module.End ℂ (U × V × W)}
namespace WittData
variable (Z : WittData C D H) (hs : RowType C s 0) (hn : RealElement C N)
  {hS : Intertwines Z.right C.J S}
  {B B' : KernelForm C.ε (orthogonal s) hS.ker.op}

variable {l : ℕ} (he : N^l = 0) (hk : 0 < finrank ℂ U)
  (hu : finrank ℂ (ker N) ≤ finrank ℂ U)
  (hd : Disjoint (range N) (range S)) (hm : Z.IsMaximal N s S)

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem bound_of_large (C : ClassicalSpace V)
    (h : finrank ℂ (ker N) ≤ finrank ℂ U) :
    finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U :=
  (Submodule.finrank_mono (show radical C.B (ker N) ≤ ker N from inf_le_left)).trans h

include Z hs hn he hk hu hd hm

/-- Any decomposition (A.8) gives a unique representative by zero extension. -/
theorem kernel_point (hL : Hermitian.Stable Z.right L) (hc : IsCompl (ker S) L)
    (B : KernelForm C.ε (orthogonal s) hm.1.ker.op) :
    ∃! T, RealElement H (Z.sectionAt N T S) ∧
      BilinForm.restrict (D.comp T) (ker S) = B.form ∧ L ≤ ker T ∧
      Z.sectionAt N T S ∈ Induced C D H N := by
  obtain ⟨T,ht,hsym,heq,hl⟩ := Z.extend_form hs hm.1.ker hL hc B
  have hx := Z.real_assemble hn (Z.adjoint_real hs hm.1) ht hsym
  refine ⟨T,⟨hx,heq,hl,?_⟩,?_⟩
  · apply (Z.induced_iff_sharp hs hn he hk (bound_of_large C hu) ⟨hx,_,T,rfl⟩).mpr
    exact (Z.kernel_sharp hs hn hd hm hx).mpr (heq.symm ▸ B.regular)
  · rintro R ⟨hr,hR,hL',_⟩
    exact Z.extend_unique hc hL' hl (Z.raw hr).2.2 hsym (hR.trans heq.symm)

theorem kernel_surjective (X : Induced C D H N) :
    ∃ B, Z.KernelGraph N s hm.1 B X.val := by
  obtain ⟨T,hx,hr,hg⟩ := Z.induced_at_fixed hs hn he hk (bound_of_large C hu)
    hu (Z.adjoint_real hs hm.1) hm.2 X.prop
  obtain ⟨B,R,hR,hB,hb⟩ := Z.kernel_restriction hs hn hd hm hx hr
  exact ⟨B,R,hR,hB,hb.trans hg⟩

/-- The equivalence is characterized on every actual form and every
representative of its induced orbit. In particular it does not involve L. -/
theorem prop_A_6_a :
    ∃! e : Quotient (KernelForm.congruence C.ε (orthogonal s) hm.1.ker.op) ≃
        Quotient (inducedOrbits C D H N),
      ∀ B (X : Induced C D H N), Z.KernelGraph N s hm.1 B X.val →
        e (Quotient.mk _ B) = Quotient.mk _ X := by
  refine quotient_of_relation _ _ (fun B (X : Induced C D H N) ↦ Z.KernelGraph N s hm.1 B X.val) ?_
    (Z.kernel_surjective hs hn he hk hu hd hm)
    (fun _ _ _ _ ↦ Z.kernel_graph_iff hs hn hd hm)
  intro B
  obtain ⟨L,hL,hc⟩ := (Z.right_sq hs).complement hm.1.ker
  obtain ⟨T,⟨hx,hB,_,hi⟩,_⟩ := Z.kernel_point hs hn he hk hu hd hm hL hc B
  exact ⟨⟨_,hi⟩,T,hx,hB,RealOrbit.refl _ _⟩

end WittData
end BMSZ.Orbit.Parabolic
