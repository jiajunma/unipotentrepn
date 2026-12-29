import CombUnipotent.Howe.PairedAlgebraicHead

/-!
# Individual occurrence in the polynomial oscillator

A map intertwining just the source gives a nonzero functional on the
full quotient for the restricted dual. Conversely take a simple
quotient, undo contraction and evaluate a target coefficient.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable (Z : Model s t α β b) (hs : ClassicalCover s) (ht : ClassicalCover t)
  (M : HC s X) (N : HC t Y)

def PolynomialOccurs : Prop :=
  ∃ f : Pol ι →ₗ[ℂ] X, f ≠ 0 ∧ (∀ g p, f (a g p) = M.K g (f p)) ∧
    ∀ A p, f (Z.omega A p) = M.D A (f p)

theorem full_of_occurs (h : Z.PolynomialOccurs M) :
    Nontrivial (Z.Full (M.restrictedDual hs)) := by
  obtain ⟨f,hf,hk,hd⟩ := h
  let D := M.restrictedDual hs
  let F := TensorProduct.lift (M.evaluation.comp f)
  have hr : Z.relations D ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ (⟨A,p,l,rfl⟩|⟨g,p,l,rfl⟩)
    · apply LinearMap.mem_ker.mpr
      rw [map_add]
      change l.val (f (Z.omega A p)) + -l.val (M.D A (f p)) = 0
      rw [hd,add_neg_cancel]
    apply LinearMap.mem_ker.mpr
    rw [map_sub]
    change l.val (M.K g⁻¹ (f (a g p))) - l.val (f p) = 0
    rw [hk]
    have e : M.K g⁻¹ (M.K g (f p)) = f p := by
      change (M.K g⁻¹ * M.K g) (f p) = _
      rw [← map_mul,inv_mul_cancel,map_one]
      rfl
    rw [e,sub_self]
  obtain ⟨p,hp⟩ := not_forall.mp (mt (fun h ↦ LinearMap.ext (f := f) (g := 0) h) hf)
  obtain ⟨l,hl⟩ := M.restricted_separates hs hp
  refine ⟨Z.q D p l,0,fun e ↦ hl ?_⟩
  let q := (Z.relations D).liftQ F hr
  change q (Z.q D p l) = 0
  rw [e,map_zero]

include hs in
theorem occurs_of_matches (h : Z.Matches M N) : Z.PolynomialOccurs M := by
  obtain ⟨f,hf⟩ := h
  let E := Z.contract_paired M hs N
  have hn := (map_ne_zero_iff E (Z.contract_injective M hs N)).mpr hf
  obtain ⟨p,l,hp⟩ := (E f).nonzero_iff.mp hn
  obtain ⟨D,hD⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ _).mp hp)
  let C := (TensorProduct.rid ℂ X).toLinearMap.comp (D.lTensor X)
  have eq (A : Module.End ℂ X) (v : X ⊗[ℂ] Y) : C (A.rTensor Y v) = A (C v) := by
    induction v using TensorProduct.inductionOn with
    | tmul x y => simp [C]
    | add u v hu hv => simp [hu,hv]
  refine ⟨C.comp f.val,?_,fun g v ↦ ?_,fun A v ↦ ?_⟩
  · intro he
    apply hD
    change D (M.slice (f.val p) l) = 0
    rw [M.eval_slice]
    change l.val ((C.comp f.val) p) = 0
    rw [he,LinearMap.zero_apply,map_zero]
  · rw [LinearMap.comp_apply,(Z.paired_laws M N f).source,eq]; rfl
  rw [LinearMap.comp_apply,(Z.paired_laws M N f).sourceLie,eq]; rfl

include ht in
theorem matches_of_full (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (hm : M.Irreducible) (h : Nontrivial (Z.Full (M.restrictedDual hs))) :
    ∃ (Y : Type) (ay : AddCommGroup Y) (my : Module ℂ Y) (N : HC t Y), N.Irreducible ∧
      Z.Matches M N := by
  obtain ⟨T,⟨hr,_,he⟩,_⟩ := Z.paired_algebraic_head hs ht M hv hm
  rcases he with he|⟨L,⟨_,hi,_,_⟩,_⟩
  · exact False.elim (not_nontrivial_iff_subsingleton.mpr he h)
  refine ⟨_,_,_,HC.quotient L.prop,hi,?_⟩
  exact (Z.matches_iff_head hs ht M hr _ hm hi L hi).mpr (HC.Isomorphic.refl _)

include hs ht in
theorem polynomial_occurrence
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (hm : M.Irreducible) :
    Z.PolynomialOccurs M ↔
      ∃ (Y : Type) (ay : AddCommGroup Y) (my : Module ℂ Y) (N : HC t Y), N.Irreducible ∧
        Z.Matches M N := by
  refine ⟨fun h ↦ Z.matches_of_full hs ht M hv hm (Z.full_of_occurs hs M h),?_⟩
  rintro ⟨Y,_,_,N,_,h⟩
  exact Z.occurs_of_matches hs M N h

end BMSZ.AC.Model
