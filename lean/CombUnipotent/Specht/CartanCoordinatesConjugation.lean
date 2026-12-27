import CombUnipotent.Specht.CartanCoordinatesReal

/-!
# Recovering the compact colours from the real structure

Use row vectors in a complex hyperbolic basis with Gram matrix gram.
Real conjugation is coefficientwise conjugation followed by a signed
permutation matrix. Its signs on the compact coordinates record whether
the corresponding real plane is positive or negative definite.
-/

noncomputable section
namespace BMSZ.Counting.Wreath.TypeD.Lines
open Equiv Finset SignedPerm Paired Roots Sum
open scoped Classical ComplexConjugate

variable {I : Type} {s r t : ℕ} {K : Type}

private theorem nz {z : Doubled I → ℂ} (hz : Reciprocal z) (x : Doubled I) : z x ≠ 0 :=
  fun h ↦ (show (0 : ℂ) ≠ 1 from zero_ne_one) (by simpa [h] using hz x)

private theorem mul_entry [DecidableEq I] [Fintype I] (p q : Perm (Doubled I))
    (z w : Doubled I → ℂ) (x y : Doubled I) :
    (matrix p z * matrix q w) x y = if q (p x) = y then z x * w (p x) else 0 := by
  simp only [Matrix.mul_apply,matrix_apply,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  simp only [mul_ite,mul_zero]

private theorem conj_matrix [DecidableEq I] (p : Perm (Doubled I)) (z : Doubled I → ℂ) :
    (matrix p z).map (starRingEnd ℂ) = matrix p (fun x ↦ conj (z x)) := by
  ext x y
  simp only [Matrix.map_apply,matrix_apply]
  split <;> simp

def compactAxis : Axes t s r K → Bool
  | .inr (.inl _) => true
  | _ => false

abbrev LinesOf (t s r : ℕ) (K : Type) := Doubled (Axes t s r K)

def bar (t s r : ℕ) (K : Type) : Perm (LinesOf t s r K) :=
  onLines (realAction t s r K)

/-- The coefficient of real conjugation is negative on negative compact planes. -/
def coeff (x : LinesOf t s r K) : ℂ :=
  if compactAxis x.1 then (if positive x.1 then 1 else -1) else 1

theorem bar_sq (x : LinesOf t s r K) : bar t s r K (bar t s r K x) = x := by
  rcases x with ⟨⟨i,a⟩|((u|v)|k),b⟩ <;>
    norm_num [bar,onLines_apply,realAction,compact,complexPair]

theorem compact_iff (x : LinesOf t s r K) :
    bar t s r K x = Paired.swap _ x ↔ compactAxis x.1 = true := by
  rcases x with ⟨⟨i,_|_⟩|((u|v)|k),b⟩ <;> cases b <;>
    norm_num [bar,onLines_apply,realAction,compact,complexPair,compactAxis]

theorem coeff_bar (x : LinesOf t s r K) : coeff (bar t s r K x) = coeff x := by
  rcases x with ⟨i|((u|v)|k),b⟩ <;>
    simp [bar,onLines_apply,realAction,compact,complexPair,coeff,compactAxis,positive]

theorem coeff_reciprocal : Reciprocal (coeff (t := t) (s := s) (r := r) (K := K)) := by
  rintro ⟨i,b⟩
  simp only [coeff,Paired.swap_apply]
  split_ifs <;> simp_all

private theorem compact_preserved {p : Perm (LinesOf t s r K)}
    (hp : PairedLines p) (hr : Commute p (bar t s r K)) (x : LinesOf t s r K) :
    compactAxis (p x).1 = compactAxis x.1 := by
  have he : p (bar t s r K x) = bar t s r K (p x) := DFunLike.congr_fun hr.eq x
  apply Bool.eq_iff_iff.mpr
  rw [← compact_iff,← compact_iff,← he,← hp x,p.injective.eq_iff]

variable [DecidableEq K] [Fintype K]

/-- With row vectors the antilinear involution acts as v ↦ conj(v) J. -/
def J (t s r : ℕ) (K : Type) [DecidableEq K] : Matrix (LinesOf t s r K) (LinesOf t s r K) ℂ :=
  matrix (bar t s r K) coeff

theorem J_involution :
    (J t s r K).map (starRingEnd ℂ) * J t s r K = 1 := by
  rw [J,conj_matrix]
  ext x y
  rw [mul_entry,bar_sq,coeff_bar,Matrix.one_apply]
  simp only [coeff]
  split_ifs <;> simp

theorem J_gram : J t s r K * gram _ * (J t s r K).transpose = gram _ :=
  (gram_iff _ _).mpr ⟨onLines_paired _,coeff_reciprocal⟩

def Compatible (A : Matrix (LinesOf t s r K) (LinesOf t s r K) ℂ) : Prop :=
  J t s r K * A = A.map (starRingEnd ℂ) * J t s r K

theorem compatible_iff (p : Perm (LinesOf t s r K)) {z : LinesOf t s r K → ℂ}
    (hz : Reciprocal z) :
    Compatible (matrix p z) ↔ Commute p (bar t s r K) ∧
      ∀ x, coeff x * z (bar t s r K x) = conj (z x) * coeff (p x) := by
  rw [Compatible,J,conj_matrix,← Matrix.ext_iff]
  simp only [mul_entry]
  constructor
  · intro h
    have he (x : LinesOf t s r K) :
        p (bar t s r K x) = bar t s r K (p x) ∧
        coeff x * z (bar t s r K x) = conj (z x) * coeff (p x) := by
      have hx := h x (p (bar t s r K x))
      rw [ite_eq_left rfl] at hx
      split at hx
      · exact ⟨Eq.symm (by assumption),hx⟩
      · exact (mul_ne_zero (nz coeff_reciprocal x) (nz hz _) hx).elim
    exact ⟨Equiv.ext (fun x ↦ (he x).1),fun x ↦ (he x).2⟩
  · rintro ⟨hc,he⟩ x y
    have hx : p (bar t s r K x) = bar t s r K (p x) := DFunLike.congr_fun hc.eq x
    rw [hx,he]

private theorem no_negative_norm (a : ℂ) : a * conj a ≠ -1 := by
  intro h
  rw [Complex.mul_conj] at h
  have he := congrArg Complex.re h
  simp at he
  exact (Complex.normSq_nonneg a).not_gt (by rw [he]; exact neg_one_lt_zero)

/-- The compact colour cannot be reversed by any choice of reciprocal scalars. -/
theorem preserves_real {p : Perm (LinesOf t s r K)} {z : LinesOf t s r K → ℂ}
    (hp : PairedLines p) (hz : Reciprocal z) (h : Compatible (matrix p z)) : RealLines p := by
  obtain ⟨hc,he⟩ := (compatible_iff p hz).mp h
  refine ⟨hc,?_⟩
  intro x
  have ha := compact_preserved hp hc x
  by_cases hm : compactAxis x.1 = true
  · have hu := he x
    rw [(compact_iff x).mpr hm] at hu
    have hv := congrArg (fun y ↦ z x * y) hu
    have hw := hz x
    by_contra hh
    cases h₀ : positive x.1 <;> cases h₁ : positive (p x).1 <;>
      simp [coeff,ha,hm,h₀,h₁,hw] at hv hh
    · exact no_negative_norm _ hv.symm
    · exact no_negative_norm (z x) (by simpa using congrArg Neg.neg hv.symm)
  · have hn (y : LinesOf t s r K) (hy : compactAxis y.1 ≠ true) : positive y.1 = false := by
      rcases y with ⟨i|((a|b)|k),u⟩ <;> simp_all only [compactAxis,positive,ne_eq,not_true_eq_false]
    exact (hn _ (by rw [ha]; exact hm)).trans (hn _ hm).symm

theorem unit_compatible {p : Perm (LinesOf t s r K)} (hp : PairedLines p) (hr : RealLines p) :
    Compatible (matrix p (fun _ ↦ 1)) := by
  have hc : Commute p (bar t s r K) := hr.1
  apply (compatible_iff p (show Reciprocal (fun _ ↦ 1) by intro; simp)).mpr
  exact ⟨hc,fun x ↦ by simp [coeff,compact_preserved hp hc x,hr.2 x]⟩

/-- Conditions on an actual matrix in the chosen basis. -/
def SpecialReal (A : Matrix (LinesOf t s r K) (LinesOf t s r K) ℂ) : Prop :=
  A * gram _ * A.transpose = gram _ ∧ A.det = 1 ∧ Compatible A

/-- The real orthogonality condition in the hyperbolic basis leaves exactly the normalizer
model in type D. Every admissible permutation is realized with all multipliers one. -/
theorem special_real_iff (p : Perm (LinesOf t s r K)) :
    (∃ z, SpecialReal (matrix p z)) ↔
      ∃! x : realWeyl t s r K, onLines (normalMap t s r K x.val) = p := by
  constructor
  · rintro ⟨z,hg,hd,hc⟩
    obtain ⟨hp,hz⟩ := (gram_iff _ _).mp hg
    exact ((realWeyl_iff p z).mp ⟨⟨hg,hd⟩,preserves_real hp hz hc⟩).2
  · intro h
    obtain ⟨⟨hg,hd⟩,hr⟩ := (realWeyl_iff p (fun _ ↦ 1)).mpr ⟨by intro; simp,h⟩
    exact ⟨_,hg,hd,unit_compatible ((gram_iff _ _).mp hg).1 hr⟩

/-- The two-colour stabilizer with compatibility imposed on the real matrix itself. -/
theorem special_stabilizer_iff {c d : ℕ} (p : Perm (LinesOf t s r (Fin c ⊕ Fin d))) :
    ((∃ z, SpecialReal (matrix p z)) ∧ ∀ i, selected (p i).1 = selected i.1) ↔
      ∃! x : stabilizer t s r c d, onLines (embed false t s r c d x.val) = p := by
  rw [special_real_iff]
  have hz : Reciprocal (fun _ : LinesOf t s r (Fin c ⊕ Fin d) ↦ (1 : ℂ)) := by intro; simp
  have hr := realWeyl_iff p (fun _ ↦ 1)
  have hs := stabilizer_coordinates p (fun _ ↦ 1)
  rw [and_iff_right hz] at hr hs
  rw [← hr,hs]

end BMSZ.Counting.Wreath.TypeD.Lines
