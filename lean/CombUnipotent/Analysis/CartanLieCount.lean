import CombUnipotent.Analysis.CartanLieAssembly

/-! # Signed triangular slots and the size of the positive index set -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

open Finset

/-- Diagonal entries of the bilinear coordinate matrix are kept
precisely in the symplectic Lie algebras. -/
def diagonal (R : Signature) : Bool :=
  match R.kind with
  | .B | .D | .Dstar => false
  | _ => true

def sign (R : Signature) : ℂ := if diagonal R then -1 else 1

def grading (R : Signature) : ℂ :=
  match R.kind with
  | .B | .D | .Cstar => 1
  | _ => -1

/-- Both structural signs matter when passing from the defining
spectrum to the adjoint spectrum. -/
structure Matched (C : ClassicalSpace V) (R : Signature) : Prop where
  signature : C.gradingSignature = (R.p,R.q)
  eps : C.ε = sign R
  d : C.d = grading R

theorem Matched.fits (h : Matched C R) : R.Fits C := by
  refine ⟨h.signature,?_⟩
  rw [h.eps,h.d]
  cases e : R.kind <;> norm_num [Signature.copies,grading,sign,diagonal,e]

theorem Matched.copies (h : Matched C R) : Regular.RealCopies R C := by
  rw [Regular.RealCopies,h.eps,h.d]
  cases e : R.kind <;> norm_num [Signature.copies,grading,sign,diagonal,e]

abbrev Triangle (n : ℕ) (d : Bool) :=
  Σ i : Fin n, ↥(if d then Iic i else Iio i)

theorem triangle_le {n d} (z : Triangle n d) : z.2.val ≤ z.1 := by
  have h := z.2.property
  split at h
  · exact mem_Iic.mp h
  · exact (mem_Iio.mp h).le

theorem triangle_diag {n d} (z : Triangle n d) (he : z.2.val = z.1) : d = true := by
  have h := z.2.property
  split at h
  · assumption
  · exact ((mem_Iio.mp h).ne he).elim

theorem triangle_ext {n d} {z z' : Triangle n d} (h : z.1 = z'.1) (h' : z.2.val = z'.2.val) :
    z = z' := by
  rcases z with ⟨i,x⟩
  rcases z' with ⟨j,y⟩
  change i = j at h
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext h')

theorem triangle_card (n : ℕ) (d : Bool) :
    Fintype.card (Triangle n d) = n.choose 2 + (if d then n else 0) := by
  have he : (∑ i : Fin n, i.val) = n.choose 2 := by
    rw [← Finset.sum_range (f := fun i ↦ i),sum_range_id,Nat.choose_two_right]
  cases d
  · change Fintype.card (Σ i : Fin n, ↥(Iio i)) = n.choose 2 + 0
    simp only [Fintype.card_sigma,Fintype.card_coe,Fin.card_Iio,he,add_zero]
  · change Fintype.card (Σ i : Fin n, ↥(Iic i)) = n.choose 2 + n
    simp only [Fintype.card_sigma,Fintype.card_coe,Fin.card_Iic,sum_add_distrib,he]
    simp

theorem triangle_long (R : Signature) :
    Fintype.card (Triangle R.copies (diagonal R)) = R.long := by
  rw [triangle_card,R.multiplicities.2.2]
  cases e : R.kind <;> simp [diagonal,e,Nat.choose_succ_succ] <;> omega

theorem sum_above (n : ℕ) : (∑ i : Fin n, #(Ioi i)) * 2 = n * (n-1) := by
  have h : (∑ i : Fin n, #(Ioi i)) = ∑ i : Fin n, i.val := by
    rw [← Equiv.sum_comp (Fin.revPerm (n := n)) (fun i ↦ i.val)]
    apply sum_congr rfl
    intro i _
    rw [Fin.card_Ioi]
    change n - 1 - i.val = i.rev.val
    rw [Fin.val_rev]
    omega
  rw [h,← Finset.sum_range (f := fun i ↦ i),sum_range_id_mul_two]

theorem card_positive (R : Signature) :
    Fintype.card R.Positive =
      R.rank * (R.rank - 1) * R.pair + R.rank * (R.short + R.long) := by
  unfold Signature.Positive
  rw [Fintype.card_sigma]
  simp only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,sum_add_distrib]
  rw [← Finset.sum_mul,← mul_assoc,sum_above]

end BMSZ.Analysis.Polar.Lie
