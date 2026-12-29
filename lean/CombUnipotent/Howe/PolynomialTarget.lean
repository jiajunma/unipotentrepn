import CombUnipotent.Howe.OppositeModel
import CombUnipotent.Howe.AlgebraicGraph

/-!
# From a target map to a paired quotient in the original order

The compact operators on polynomials are the original operators.
Only the matrix realization of the restored source is transported.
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

def PolynomialTargetOccurs : Prop :=
  ∃ f : Pol ι →ₗ[ℂ] Y, f ≠ 0 ∧ (∀ h p, f (b.move h p) = N.K h (f p)) ∧
    ∀ B p, f (Z.omegaLeft B p) = N.D B (f p)

theorem exchange_occurs :
    Z.PolynomialTargetOccurs N ↔
    (let R := Z.exchanged;
      letI := (pullback (Complex.I • β) (Complex.I • α)).toAlgebra;
      letI := (pullback (Complex.I • α) (Complex.I • β)).toAlgebra;
      R.PolynomialOccurs N) := by
  unfold PolynomialTargetOccurs PolynomialOccurs
  simp only [Z.exchanged_omega]

theorem restore_match (R : HC (oppositeCover s) X)
    (h :
      (let C := Z.exchanged;
        letI := (pullback (Complex.I • β) (Complex.I • α)).toAlgebra;
        letI := (pullback (Complex.I • α) (Complex.I • β)).toAlgebra;
        C.Matches N R)) : Z.Matches R.restore N := by
  obtain ⟨f,hf⟩ := h
  let e := TensorProduct.comm ℂ Y X
  have hl (A : Module.End ℂ X) (v : Y ⊗[ℂ] X) :
      e (A.lTensor Y v) = A.rTensor Y (e v) := by
    induction v using TensorProduct.inductionOn with
    | tmul y x => simp [e]
    | add u v hu hv => simp [hu,hv]
  have hr (B : Module.End ℂ Y) (v : Y ⊗[ℂ] X) :
      e (B.rTensor X v) = B.lTensor X (e v) := by
    induction v using TensorProduct.inductionOn with
    | tmul y x => simp [e]
    | add u v hu hv => simp [hu,hv]
  obtain ⟨hs₁,hs₂,ht₁,ht₂⟩ :=
    (let C := Z.exchanged;
      letI := (pullback (Complex.I • β) (Complex.I • α)).toAlgebra;
      letI := (pullback (Complex.I • α) (Complex.I • β)).toAlgebra;
      C.paired_laws N R f)
  have law : Z.PairedLaws R.restore N (e.toLinearMap.comp f.val) := by
    constructor
    · intro g p
      exact (congrArg e (ht₁ g p)).trans (hl _ _)
    · intro A p
      rw [← Z.exchanged_omegaLeft]
      exact (congrArg e (ht₂ (reverseLie Q A) p)).trans (hl _ _)
    · intro k p
      exact (congrArg e (hs₁ k p)).trans (hr _ _)
    intro B p
    rw [← Z.exchanged_omega]
    exact (congrArg e (hs₂ B p)).trans (hr _ _)
  refine ⟨⟨_,law⟩,fun k ↦ hf (Subtype.ext (LinearMap.ext fun p ↦ e.injective ?_))⟩
  exact (DFunLike.congr_fun (congrArg Subtype.val k) p).trans (map_zero e).symm

include hs in
theorem target_of_matches (h : Z.Matches M N) : Z.PolynomialTargetOccurs N := by
  obtain ⟨f,hf⟩ := h
  have he := Z.paired_laws M N f
  obtain ⟨p,l,hp⟩ := ((Z.contract_paired M hs N) f).nonzero_iff.mp
    ((map_ne_zero_iff _ (Z.contract_injective M hs N)).mpr hf)
  let F := M.slice.comp f.val
  refine ⟨F.flip l,fun hz ↦ hp (DFunLike.congr_fun hz p),?_,?_⟩
  · intro k p
    change M.slice (f.val (b.move k p)) l = _
    rw [he.target,M.slice_left]
    rfl
  intro B p
  change M.slice (f.val (Z.omegaLeft B p)) l = _
  rw [he.targetLie,M.slice_left]
  rfl

include hs ht in
theorem polynomial_target_occurrence
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (hn : N.Irreducible) :
    Z.PolynomialTargetOccurs N ↔
      ∃ (X : Type) (ax : AddCommGroup X) (mx : Module ℂ X) (M : HC s X),
        M.Irreducible ∧ Z.Matches M N := by
  constructor
  · intro h
    have h' := (Z.exchange_occurs N).mp h
    have hv' := exchange_vacuum Z.chart.dual hv
    have e :=
      (let C := Z.exchanged;
       letI := (pullback (Complex.I • β) (Complex.I • α)).toAlgebra;
       letI := (pullback (Complex.I • α) (Complex.I • β)).toAlgebra;
       (C.polynomial_occurrence ht hs.opposite N hv' hn).mp h')
    obtain ⟨X,_,_,R,hr,hm⟩ := e
    exact ⟨_,_,_,R.restore,HC.restore_simple hr,Z.restore_match N R hm⟩
  rintro ⟨X,_,_,M,_,h⟩
  exact Z.target_of_matches hs M N h

end BMSZ.AC.Model
