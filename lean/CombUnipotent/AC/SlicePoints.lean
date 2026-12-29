import CombUnipotent.AC.SliceRegular

/-! # Finite presentation by generators and evaluation on the Cartan slice -/

noncomputable section
namespace BMSZ.AC.Affine
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {M : Type} [AddCommGroup M] [Module ℂ M]

open MvPolynomial
variable [FiniteDimensional ℂ V]

theorem finite_type (Q : ClassicalSpace V) : Algebra.FiniteType ℂ (RingOf Q) := by
  let b := Module.finBasis ℂ (Coordinate V)
  let f := aeval (R := ℂ) (fun i ↦ coordinate Q (b i))
  have hf (l : Coordinate V) : coordinate Q l ∈ f.range := by
    rw [← b.sum_repr l,map_sum]
    apply Subalgebra.sum_mem
    intro i _
    rw [map_smul]
    exact f.range.smul_mem ⟨X i,aeval_X _ _⟩ _
  apply Algebra.FiniteType.of_surjective f
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (vanish Q) a
  change restrict Q p ∈ f.range
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← algebraMap_eq,(restrict Q).commutes]
    exact f.range.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact f.range.add_mem hp hq
  | mul_X p l hp => rw [map_mul]; exact f.range.mul_mem hp (hf l)

omit [FiniteDimensional ℂ V] in
theorem evaluate_X (x : Q.p) (l : Coordinate V) : evaluate x (coordinate Q l) = l x.val :=
  MvPolynomial.eval_X _

/-- Every complex character is evaluation at an actual matrix in the slice. -/
theorem points (Q : ClassicalSpace V) : Function.Bijective (@evaluate V _ _ Q) := by
  constructor
  · intro x y e
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro l
    rw [map_sub,← evaluate_X x,← evaluate_X y,e,sub_self]
  intro η
  obtain ⟨T,hT⟩ := (Module.evalEquiv ℂ (Module.End ℂ V)).surjective
    (η.toLinearMap.comp (coordinate Q))
  have he (l : Coordinate V) : η (coordinate Q l) = l T := (LinearMap.congr_fun hT l).symm
  have ht : T ∈ Q.p := by
    apply (Submodule.Quotient.mk_eq_zero Q.p).mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro u
    have hu : coordinate Q (u.comp Q.p.mkQ) = 0 := by
      apply point_ext
      intro x
      rw [evaluate_X,LinearMap.comp_apply,map_zero,
        show Q.p.mkQ x.val = 0 from (Submodule.Quotient.mk_eq_zero Q.p).mpr x.prop,map_zero]
    exact (he (u.comp Q.p.mkQ)).symm.trans (by rw [hu,map_zero])
  refine ⟨⟨T,ht⟩,AlgHom.ext fun a ↦ ?_⟩
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (vanish Q) a
  induction p using MvPolynomial.induction_on with
  | C c => rw [← algebraMap_eq]; simp
  | add _ _ hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p l hp =>
    rw [map_mul,map_mul,map_mul,hp]
    exact congrArg (_ * ·) ((evaluate_X ⟨T,ht⟩ l).trans (he l).symm)

end BMSZ.AC.Affine
