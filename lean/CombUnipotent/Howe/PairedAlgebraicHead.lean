import CombUnipotent.Howe.AlgebraicMultiplicity
import CombUnipotent.AC.RealizedLength

/-!
# The full lift at the dual source and its simple head

Use the same realization of the polynomial quotient for finite length,
the unique maximal proper submodule and the dimension criterion.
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

open Analysis.SectionTen.HarishChandra

variable (Z : Model s t α β b) (hs : ClassicalCover s) (ht : ClassicalCover t)
  (M : HC s X) {T : HC t (Z.Full (M.restrictedDual hs))}
  (hr : Z.Realizes (M.restrictedDual hs) T) (N : HC t Y)

include hr in
def paired_arrows (hm : FiniteTypes M.K) :
    Z.AlgebraicPaired M N ≃ₗ[ℂ] T.arrows N :=
  (Z.paired_equiv M hs N hm).trans (Z.joint_equiv (M.restrictedDual hs) hr N).symm

include hr in
theorem matches_iff_quotient (hm : FiniteTypes M.K) (hn : N.Irreducible) :
    Z.Matches M N ↔
      ∃ q : Z.Full (M.restrictedDual hs) →ₗ[ℂ] Y, T.Respects N q ∧ Function.Surjective q := by
  let E := Z.paired_equiv M hs N hm
  rw [← Z.simple_quotient_iff (M.restrictedDual hs) hr N hn]
  exact ⟨fun ⟨f,h⟩ ↦ ⟨E f,(map_ne_zero_iff E E.injective).mpr h⟩,
    fun ⟨f,h⟩ ↦ ⟨E.symm f,(map_ne_zero_iff E.symm E.symm.injective).mpr h⟩⟩

include ht hr in
theorem matches_iff_head (hm : M.Irreducible) (hn : N.Irreducible)
    (L : T.Parts) (hl : (HC.quotient L.prop).Irreducible) :
    Z.Matches M N ↔ (HC.quotient L.prop).Isomorphic N := by
  have h : FiniteTypes M.K := HC.finiteTypes_of_length (V := V) (s := s) M hs hm.length
  have hf : Z.Matches M (HC.quotient L.prop) :=
    (Z.matches_iff_quotient hs M hr _ h hl).mpr
      ⟨_,T.arrow_laws _ (HC.quotientArrow L),L.val.mkQ_surjective⟩
  refine ⟨Z.unique_algebraic_target hs ht M _ N hm hl hn hf,?_⟩
  rintro ⟨e,he⟩
  exact (Z.matches_iff_quotient hs M hr N h hn).mpr
    ⟨_,he.comp (T.arrow_laws _ (HC.quotientArrow L)),e.surjective.comp L.val.mkQ_surjective⟩

include ht in
theorem paired_algebraic_head
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (hm : M.Irreducible) :
    ∃! T : HC t (Z.Full (M.restrictedDual hs)),
      Z.Realizes (M.restrictedDual hs) T ∧ T.FiniteLength ∧
      (Subsingleton (Z.Full (M.restrictedDual hs)) ∨
       ∃! L : T.Parts, L.val ≠ ⊤ ∧ (HC.quotient L.prop).Irreducible ∧
         (∀ U : T.Parts, U.val ≠ ⊤ → U ≤ L) ∧
         ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (N : HC t Y), N.Irreducible →
           (finrank ℂ (Z.AlgebraicPaired M N) = 1 ↔ (HC.quotient L.prop).Isomorphic N)) := by
  let D := M.restrictedDual hs
  have hd := M.restricted_simple hs hm
  obtain ⟨A,ha,hA⟩ := Z.algebraic_length hs ht hv _ D hd.length
  refine ⟨A,⟨ha,hA,?_⟩,fun B h ↦ (Z.realization ht hv _ D).unique h.1 ha⟩
  rcases Z.algebraic_head hs ht D hd A ha with h|⟨L,⟨hl,hi,he⟩,hu⟩
  · exact .inl h
  refine .inr ⟨L,⟨hl,hi,he,?_⟩,fun U h ↦ hu U ⟨h.1,h.2.1,h.2.2.1⟩⟩
  intro Y _ _ N hn
  exact (Z.algebraic_multiplicity hs ht M N hm hn).2.1.trans
    (Z.matches_iff_head hs ht M ha N hm hn L hi)

end BMSZ.AC.Model
