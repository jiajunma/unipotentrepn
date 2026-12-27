import CombUnipotent.Cartans.RealMatrixPacketRestrictions

/-! # Normalizer reindexing of the regular Cartan numerators -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G V U : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (T : OrbitTable G)

open CartanB CartanB.Langlands

/-- A finite list of real Weyl representatives in each row. Their
imaginary signs are computed on the concrete normalizers. -/
structure Numerator (M : T.Chambers) (U : Type) [AddCommGroup U] [Module ℂ U] where
  N : T.C → Type
  [finite : ∀ i, Fintype (N i)]
  [nonempty : ∀ i, Nonempty (N i)]
  normal (i : T.C) : N i → Langlands.N (M i).t (M i).s (M i).r (M i).A
  move (i : T.C) : T.stab i → Equiv.Perm (N i)
  square (i : T.C) (k : T.stab i) (z : N i) :
    normal i (move i k z) = normal i z * (M i).lift k⁻¹
  numerator (i : T.C) : N i → T.ambient → U
  change (i : T.C) (k : T.stab i) (z : N i) (w : T.ambient) :
    numerator i z (w*k.val) = numerator i (move i k z) w
  independent : LinearIndependent ℂ (fun p : Σ x : T.Space, N x.1 ↦
    numerator p.1.1 p.2 p.1.2.out)

attribute [instance] Numerator.finite Numerator.nonempty

namespace Numerator

variable {T} {M : T.Chambers} (A : T.Numerator M U)

def weight (i : T.C) (z : A.N i) : ℂ :=
  CartanD.sign _ _ _ _ (M i).axial (A.normal i z)

theorem weight_sq (i : T.C) (z : A.N i) : A.weight i z * A.weight i z = 1 :=
  CartanD.sign_sq _ _

theorem move_weight (i : T.C) (k : T.stab i) (z : A.N i) :
    A.weight i (A.move i k z) = A.weight i z * T.sign i k := by
  have hs : T.sign i k * T.sign i k = 1 := by
    rw [← (M i).value]
    exact CartanD.sign_sq _ _
  have hi : T.sign i k⁻¹ = T.sign i k := by
    apply mul_right_cancel₀ (IsUnit.ne_zero ((Group.isUnit k).map (T.sign i)))
    rw [← map_mul, inv_mul_cancel, map_one, hs]
  rw [weight,A.square,map_mul,(M i).value,hi]
  rfl

def alternating (i : T.C) (w : T.ambient) := ∑ z, A.weight i z • A.numerator i z w

theorem covariance (i : T.C) (k : T.stab i) (w : T.ambient) :
    A.alternating i (w*k.val) = T.sign i k • A.alternating i w := by
  have hs : T.sign i k * T.sign i k = 1 := by
    rw [← (M i).value]
    exact CartanD.sign_sq _ _
  rw [alternating,alternating,Finset.smul_sum]
  refine Fintype.sum_equiv (A.move i k) _ _ fun z ↦ ?_
  rw [A.change,A.move_weight,smul_smul,← mul_assoc,mul_comm (T.sign i k),mul_assoc,hs,mul_one]

def value (x : T.Space) := A.alternating x.1 x.2.out

theorem translated (g : T.ambient) (x : T.Space) :
    A.alternating x.1 (g * (show T.ambient from x.2.out)) =
      T.scalar g x • A.value (T.shift g x) := by
  let L := (T.row x.1).line
  have he : (show T.ambient from (L.move g x.2).out) * (L.factor g x.2).val =
      g * (show T.ambient from x.2.out) := L.factor_spec g x.2
  rw [← he]
  exact A.covariance x.1 (L.factor g x.2) (L.move g x.2).out

theorem linearIndependent : LinearIndependent ℂ A.value := by
  apply independent_sums _ A.independent (fun x ↦ A.weight x.1)
  intro x
  obtain ⟨z⟩ := A.nonempty x.1
  exact ⟨z,fun h ↦ (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [h] using A.weight_sq x.1 z)⟩

end Numerator

end BMSZ.Counting.Cartans.OrbitTable
