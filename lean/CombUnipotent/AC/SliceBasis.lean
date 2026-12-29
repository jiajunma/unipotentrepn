import CombUnipotent.AC.SlicePoints
import CombUnipotent.AC.SymbolSlice

/-! # A polynomial presentation with independent variables on the Cartan slice -/

noncomputable section
namespace BMSZ.AC.Affine
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open MvPolynomial
open scoped Classical

variable {V δ : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  [Fintype δ]

/-- An arbitrary basis of the actual noncompact space, with extensions
of its dual coordinates to the ambient endomorphisms. -/
structure Frame (Q : ClassicalSpace V) (δ : Type) where
  basis : Basis δ ℂ Q.p
  linear : δ → Coordinate V
  agrees : ∀ i, (linear i).comp Q.p.subtype = basis.coord i

def frameOf (b : Basis δ ℂ Q.p) : Frame Q δ where
  basis := b
  linear i := ((b.coord i).exists_extend (p := Q.p)).choose
  agrees i := ((b.coord i).exists_extend (p := Q.p)).choose_spec

variable (d : Frame Q δ)

theorem linear_apply (i : δ) (x : Q.p) :
    d.linear i x.val = d.basis.equivFun x i := by
  rw [Basis.equivFun_apply]
  exact LinearMap.congr_fun (d.agrees i) x

def present : MvPolynomial δ ℂ →ₐ[ℂ] RingOf Q :=
  aeval fun i ↦ coordinate Q (d.linear i)

theorem present_X (i : δ) : present d (X i) = coordinate Q (d.linear i) :=
  aeval_X _ _

theorem evaluate_present (x : Q.p) (p : MvPolynomial δ ℂ) :
    evaluate x (present d p) = eval (d.basis.equivFun x) p := by
  change evaluate x (aeval (fun i ↦ coordinate Q (d.linear i)) p) = _
  rw [comp_aeval_apply]
  simp only [evaluate_X,linear_apply,aeval_eq_eval]

theorem present_injective : Function.Injective (present d) := by
  intro p q e
  apply MvPolynomial.funext
  intro z
  obtain ⟨x,rfl⟩ := d.basis.equivFun.surjective z
  rw [← evaluate_present,← evaluate_present,e]

/-- The expansion of a redundant linear generator in independent coordinates. -/
theorem coordinate_sum (u : Coordinate V) :
    coordinate Q u = present d (∑ i, C (u (d.basis i).val) * X i) := by
  apply point_ext
  intro x
  rw [evaluate_X,evaluate_present]
  simp only [map_sum,map_mul,eval_C,eval_X,Basis.equivFun_apply]
  have h := congrArg (u.comp Q.p.subtype) (d.basis.sum_repr x)
  simp only [map_sum,map_smul,smul_eq_mul,LinearMap.comp_apply,Submodule.subtype_apply] at h
  exact h.symm.trans (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

theorem present_surjective : Function.Surjective (present d) := by
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (vanish Q) a
  change restrict Q p ∈ (present d).range
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← algebraMap_eq,(restrict Q).commutes]
    exact (present d).range.algebraMap_mem _
  | add p r hp hr => rw [map_add]; exact (present d).range.add_mem hp hr
  | mul_X p u hp =>
    rw [map_mul]
    exact (present d).range.mul_mem hp ⟨_,(coordinate_sum d u).symm⟩

def basisEquiv : MvPolynomial δ ℂ ≃ₐ[ℂ] RingOf Q :=
  AlgEquiv.ofBijective (present d) ⟨present_injective d,present_surjective d⟩

theorem basisEquiv_X (i : δ) : basisEquiv d (X i) = coordinate Q (d.linear i) :=
  present_X d i

theorem direction_sum [FiniteDimensional ℂ V] (u : Coordinate V) :
    HC.direction Q u = ∑ i, u (d.basis i).val • HC.direction Q (d.linear i) :=
  Symbols.direction_sum d.basis d.linear d.agrees u

end BMSZ.AC.Affine
