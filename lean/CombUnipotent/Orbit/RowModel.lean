import CombUnipotent.Orbit.CornerSignature

/-! # A concrete real form for every allowed row signature -/

noncomputable section

namespace BMSZ.Orbit

open Module Analysis ClassicalSpace SYD

/-- A model of a multiplicity space. The underlying space can depend on
the type and on both entries of the prescribed signature. -/
structure RowModel where
  V : Type
  [add : AddCommGroup V]
  [module : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  space : ClassicalSpace V

attribute [instance] RowModel.add RowModel.module RowModel.finite

namespace RowModel

def ofSpace {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) : RowModel := ⟨V,C⟩

/-- The choices are O(p,q), Sp(p/2,q/2), Sp(2p,ℝ) and O*(2p).
For the latter two types the two indices have to agree. -/
def model (s : Kind) (z : Signs) :=
  if oddFree s then
    if quaternionic s then ofSpace (quaternionicSymplectic (z.1/2) (z.2/2))
    else ofSpace (ClassicalSpace.orthogonal z.1 z.2)
  else
    if quaternionic s then ofSpace (quaternionicOrthogonal z.1)
    else ofSpace (symplectic z.1)

theorem type (s : Kind) (z : Signs) : RowType (model s z).space s 0 := by
  generalize he : model s z = Y
  unfold model at he
  split_ifs at he with ho hq hq <;> subst Y <;> constructor <;>
    simp only [pow_zero,mul_one,ho,hq,↓reduceIte]
  · rfl
  · exact mul_one _
  · rfl
  · exact mul_one _
  · rfl
  · exact one_mul _
  · rfl
  · exact (neg_one_mul (-1 : ℂ)).trans (neg_neg _)

theorem signature {s : Kind} {z : Signs} (hz : RowOK s z) :
    (model s z).space.gradingSignature = z := by
  unfold RowOK at hz
  generalize he : model s z = Y
  unfold model at he
  split_ifs at he with ho hq hq <;> subst Y
  · rw [ite_eq_left ho] at hz
    obtain ⟨h₁,h₂⟩ := hz hq
    exact (quaternionicSymplectic_signature (z.1/2) (z.2/2)).trans
      (show (2*(z.1/2),2*(z.2/2)) = z from Prod.ext (by dsimp; omega) (by dsimp; omega))
  · exact orthogonal_signature z.1 z.2
  · rw [ite_eq_right ho] at hz
    exact (quaternionicOrthogonal_signature z.1).trans (Prod.ext rfl hz)
  · rw [ite_eq_right ho] at hz
    exact (symplectic_signature z.1).trans (Prod.ext rfl hz)

theorem dimension {s : Kind} {z : Signs} (hz : RowOK s z) :
    finrank ℂ (model s z).V = z.1 + z.2 := by
  have h := (model s z).space.gradingSignature_sum
  rwa [signature hz,eq_comm] at h

end RowModel

theorem SYD.Permitted.corner_size {s : Kind} {z : Signs} {k : ℕ} {E : SYD}
    (hp : Permitted s k E) (hz : z ∈ choices s k E) (hk : rows E ≤ k) :
    RowOK s.dual z ∧ z.1 + z.2 + (if orthogonal s then (k - rows E) % 2 else 0) =
      k - rows E := by
  refine ⟨by simpa only [changeRows,ite_eq_left hk] using (hp.correct hz).snd,?_⟩
  have hq : quaternionic s → (k - rows E) % 2 = 0 := by
    intro h
    obtain ⟨_,_⟩ := hp.parity h
    omega
  simp only [choices,hk,↓reduceIte] at hz
  cases s <;> simp [oddFree,orthogonal,quaternionic,eqPair,mem_splits] at hz hq ⊢ <;>
    first | (subst z; dsimp; omega) | omega

end BMSZ.Orbit
