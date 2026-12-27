import CombUnipotent.Theory.GoodUnitaryFairDiagonal
import CombUnipotent.Theory.GoodUnitaryFairHom

/-! # The theta-stable parabolic and nilpotent ideal in block coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open Matrix

namespace Blocks
variable {pq : Signs} (B : Blocks pq)

abbrev Endomorphisms := Matrix B.Axes B.Axes ℂ

/-- Block distance at least n. The first two terms are q and u. -/
def band (n : ℕ) : Submodule ℂ B.Endomorphisms where
  carrier := {X | ∀ i j : B.Axes, j.1.val < i.1.val + n → X i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy i j h := by rw [Matrix.add_apply,hx i j h,hy i j h,add_zero]
  smul_mem' z _ hx i j h := by rw [Matrix.smul_apply,hx i j h,smul_zero]

theorem band_mem {n : ℕ} {X : B.Endomorphisms} :
    X ∈ B.band n ↔ ∀ i j : B.Axes, j.1.val < i.1.val + n → X i j = 0 := Iff.rfl

theorem upper_iff {X : B.Endomorphisms} :
    X ∈ B.band 0 ↔ X.BlockTriangular Sigma.fst :=
  ⟨fun h _ _ e ↦ h _ _ e,fun h _ _ e ↦ h e⟩

theorem radical_iff {X : B.Endomorphisms} :
    X ∈ B.band 1 ↔ ∀ i j : B.Axes, j.1 ≤ i.1 → X i j = 0 := by
  rw [B.band_mem]
  simp only [Nat.lt_succ_iff,Fin.le_def]

theorem band_mul {m n : ℕ} {X Y : B.Endomorphisms}
    (hx : X ∈ B.band m) (hy : Y ∈ B.band n) : X * Y ∈ B.band (m+n) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.1.val < i.1.val + m
  · rw [hx i k hk,zero_mul]
  · rw [hy k j (by omega),mul_zero]

theorem radical_ideal {X Y : B.Endomorphisms} (hx : X ∈ B.band 0)
    (hy : Y ∈ B.band 1) : X * Y - Y * X ∈ B.band 1 :=
  (B.band 1).sub_mem (B.band_mul hx hy) (B.band_mul hy hx)

theorem radical_power {X : B.Endomorphisms} (hx : X ∈ B.band 1) (n : ℕ) :
    X ^ n ∈ B.band n := by
  induction n with
  | zero => rw [pow_zero,B.upper_iff]; exact blockTriangular_one
  | succ n ih => rw [pow_succ]; exact B.band_mul ih hx

theorem nilpotent {X : B.Endomorphisms} (hx : X ∈ B.band 1) : X ^ B.signs.length = 0 := by
  ext i j
  exact B.radical_power hx _ i j (by omega)

def metric : B.Endomorphisms := diagonal (fun i ↦ Covariant.sign i.2)

theorem metric_sq : B.metric * B.metric = 1 := by
  rw [metric,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  rcases i with ⟨i,k|k⟩ <;> simp [Covariant.sign]

def cartan (X : B.Endomorphisms) : B.Endomorphisms := B.metric * X * B.metric

theorem cartan_apply (X : B.Endomorphisms) (i j : B.Axes) :
    B.cartan X i j = Covariant.sign i.2 * X i j * Covariant.sign j.2 := by
  rw [cartan,metric,mul_diagonal,diagonal_mul]

theorem cartan_twice : Function.Involutive B.cartan := by
  intro X
  rw [cartan,cartan,← Matrix.mul_assoc,← Matrix.mul_assoc,B.metric_sq,
    Matrix.one_mul,Matrix.mul_assoc,B.metric_sq,Matrix.mul_one]

theorem cartan_mul (X Y : B.Endomorphisms) : B.cartan (X * Y) = B.cartan X * B.cartan Y := by
  unfold cartan
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc B.metric B.metric,B.metric_sq,Matrix.one_mul]

theorem stable {n : ℕ} {X : B.Endomorphisms} (hx : X ∈ B.band n) :
    B.cartan X ∈ B.band n := by
  intro i j h
  rw [B.cartan_apply,hx i j h,mul_zero,zero_mul]

theorem stable_iff {n : ℕ} {X : B.Endomorphisms} :
    B.cartan X ∈ B.band n ↔ X ∈ B.band n :=
  ⟨fun h ↦ B.cartan_twice X ▸ B.stable h,B.stable⟩

end Blocks

end BMSZ.Theory.GoodUnitary.Fair
