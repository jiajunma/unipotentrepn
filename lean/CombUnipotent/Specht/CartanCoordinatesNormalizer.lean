import CombUnipotent.Specht.CartanCoordinatesTorus

/-!
# Matrix normalizer of the chosen real diagonal Cartan

The real isometries of determinant one normalizing the diagonal subgroup
have a unique decomposition into a diagonal multiplier and a permutation
from the finite real Weyl group. Colouring the split weights cuts this
down to the character stabilizer.
-/

noncomputable section
namespace BMSZ.Counting.Wreath.TypeD.Lines
open Equiv Finset SignedPerm Paired Roots
open scoped Classical ComplexConjugate

variable {I K : Type} {t s r : ℕ}

private theorem nonzero {z : Doubled I → ℂ} (hz : Reciprocal z) (x : Doubled I) : z x ≠ 0 :=
  fun h ↦ (show (0 : ℂ) ≠ 1 from zero_ne_one) (by simpa [h] using hz x)

theorem matrix_unique [DecidableEq I] {p q : Perm (Doubled I)}
    {z w : Doubled I → ℂ} (hz : Reciprocal z) (h : matrix p z = matrix q w) :
    p = q ∧ z = w := by
  have he (x : Doubled I) : p x = q x ∧ z x = w x := by
    have hh := congrArg (fun A : Matrix _ _ ℂ ↦ A x (p x)) h
    rw [matrix_apply,matrix_apply,ite_eq_left rfl] at hh
    split at hh
    · exact ⟨Eq.symm (by assumption),hh⟩
    · exact (nonzero hz x hh).elim
  exact ⟨Equiv.ext fun x ↦ (he x).1,funext fun x ↦ (he x).2⟩

variable [DecidableEq K] [Fintype K]
variable {p : Perm (LinesOf t s r K)} {z : LinesOf t s r K → ℂ}

private theorem preserved (hp : PairedLines p) (hr : RealLines p) (x : LinesOf t s r K) :
    coeff x = coeff (p x) := by
  have he := (compatible_iff p (show Reciprocal (fun _ ↦ 1) by intro; simp)).mp
    (unit_compatible hp hr)
  simpa using he.2 x

theorem torus_compatible_iff (hp : PairedLines p) (hz : Reciprocal z) :
    Compatible (matrix p z) ↔ RealLines p ∧ Torus z := by
  constructor
  · intro h
    have hr := preserves_real hp hz h
    refine ⟨hr,hz,fun x ↦ ?_⟩
    have he := ((compatible_iff p hz).mp h).2 x
    rw [← preserved hp hr x,mul_comm (conj _)] at he
    exact mul_left_cancel₀ (nonzero coeff_reciprocal x) he
  · rintro ⟨hr,ht⟩
    apply (compatible_iff p hz).mpr
    exact ⟨hr.1,fun x ↦ by rw [ht.2,← preserved hp hr x,mul_comm]⟩

/-- The diagonal multipliers are precisely the diagonal points of the chosen group. -/
theorem torus_iff (z : LinesOf t s r K → ℂ) :
    Torus z ↔ SpecialReal (Matrix.diagonal z) := by
  have hm : matrix (onLines 1) z = Matrix.diagonal z := by
    ext i j
    rw [map_one,matrix_apply,Matrix.diagonal_apply]
    rfl
  rw [← hm,SpecialReal,gram_iff]
  constructor
  · intro ht
    have hr := (realLines_iff (1 : SignedPerm (Axes t s r K))).mpr ⟨1,map_one _⟩
    exact ⟨⟨onLines_paired _,ht.1⟩,(determinant 1 ht.1).trans (map_one _),
      (torus_compatible_iff (onLines_paired _) ht.1).mpr ⟨hr,ht⟩⟩
  · rintro ⟨⟨hp,hz⟩,_,hc⟩
    exact ((torus_compatible_iff hp hz).mp hc).2

omit [DecidableEq K] [Fintype K] in
theorem pullback (hp : PairedLines p) (hc : Commute p (bar t s r K)) (hz : Torus z) :
    Torus (z ∘ p) := by
  refine ⟨fun x ↦ ?_,fun x ↦ ?_⟩
  · simp only [Function.comp_apply,hp x,hz.1 _]
  · have he : p (bar t s r K x) = bar t s r K (p x) := DFunLike.congr_fun hc.eq x
    exact (congrArg z he).trans (hz.2 _)

/-- A normalizing matrix acts on the torus by pullback on its weight lines. -/
theorem intertwine_iff {u v : LinesOf t s r K → ℂ} (hz : Reciprocal z) :
    matrix p z * Matrix.diagonal u = Matrix.diagonal v * matrix p z ↔ v = u ∘ p := by
  constructor
  · intro h
    funext x
    have he := congrArg (fun A : Matrix _ _ ℂ ↦ A x (p x)) h
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,matrix_apply,ite_eq_left rfl,
      mul_comm (v x)] at he
    exact mul_left_cancel₀ (nonzero hz x) he.symm
  · rintro rfl
    ext x y
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,matrix_apply]
    split
    · next he => subst y; exact mul_comm _ _
    · simp

theorem normalizes (h : SpecialReal (matrix p z)) : Normalizes (matrix p z) := by
  obtain ⟨hp,hz⟩ := (gram_iff _ _).mp h.1
  have hc : Commute p (bar t s r K) := (preserves_real hp hz h.2.2).1
  have hi : PairedLines p.symm := by
    intro x
    apply p.injective
    rw [p.apply_symm_apply,hp (p.symm x),p.apply_symm_apply]
  constructor
  · exact fun u hu ↦ ⟨_,pullback hp hc hu,(intertwine_iff hz).mpr rfl⟩
  · exact fun v hv ↦ ⟨_,pullback hi (show Commute p.symm _ from hc.inv_left) hv,
      (intertwine_iff hz).mpr (by ext x; simp)⟩

/-- An actual normalizer matrix determines both factors uniquely. -/
theorem matrix_normalizer (A : Matrix (LinesOf t s r K) (LinesOf t s r K) ℂ) :
    SpecialReal A ∧ Normalizes A ↔
    ∃! u : realWeyl t s r K × {z : LinesOf t s r K → ℂ // Torus z},
      A = matrix (onLines (normalMap t s r K u.1.val)) u.2.val := by
  constructor
  · rintro ⟨hs,hn⟩
    obtain ⟨p,z,rfl⟩ := monomial (hs.2.1 ▸ one_ne_zero) hn
    obtain ⟨hp,hz⟩ := (gram_iff _ _).mp hs.1
    obtain ⟨u,rfl,_⟩ := (special_real_iff p).mp ⟨z,hs⟩
    have ht := ((torus_compatible_iff hp hz).mp hs.2.2).2
    refine ⟨(u,⟨z,ht⟩),rfl,?_⟩
    rintro ⟨v,w⟩ hv
    have he := matrix_unique hz hv
    exact Prod.ext (Subtype.ext (normalMap_injective (onLines_injective he.1.symm)))
      (Subtype.ext he.2.symm)
  · rintro ⟨⟨u,z⟩,rfl,_⟩
    have hr := (realLines_iff _).mpr ⟨u.val,rfl⟩
    have h : SpecialReal (matrix (onLines (normalMap t s r K u.val)) z.val) :=
      ⟨(gram_iff _ _).mpr ⟨onLines_paired _,z.prop.1⟩,
        (determinant _ z.prop.1).trans u.prop,
        (torus_compatible_iff (onLines_paired _) z.prop.1).mpr ⟨hr,z.prop⟩⟩
    exact ⟨h,normalizes h⟩

variable {c d : ℕ}

/-- On any nonzero entry the split component-character colours agree. -/
def PreservesSelected
    (A : Matrix (LinesOf t s r (Fin c ⊕ Fin d)) (LinesOf t s r (Fin c ⊕ Fin d)) ℂ) : Prop :=
  ∀ i j, A i j ≠ 0 → selected j.1 = selected i.1

theorem preservesSelected_iff {p : Perm (LinesOf t s r (Fin c ⊕ Fin d))}
    {z : LinesOf t s r (Fin c ⊕ Fin d) → ℂ} (hz : Reciprocal z) :
    PreservesSelected (matrix p z) ↔ ∀ i, selected (p i).1 = selected i.1 := by
  constructor
  · intro he i
    exact he i (p i) (by simpa [matrix_apply] using nonzero hz i)
  · intro he i j hij
    rw [matrix_apply] at hij
    split at hij
    · next h => subst j; exact he i
    · exact (hij rfl).elim

/-- Imposing the split colour on an arbitrary real normalizer matrix recovers
the same two-block stabilizer used for the component-character action. -/
theorem matrix_stabilizer
    (A : Matrix (LinesOf t s r (Fin c ⊕ Fin d)) (LinesOf t s r (Fin c ⊕ Fin d)) ℂ) :
    (SpecialReal A ∧ Normalizes A) ∧ PreservesSelected A ↔
    ∃! u : stabilizer t s r c d × {z : LinesOf t s r (Fin c ⊕ Fin d) → ℂ // Torus z},
      A = matrix (onLines (embed false t s r c d u.1.val)) u.2.val := by
  rw [matrix_normalizer]
  constructor
  · rintro ⟨⟨⟨u,z⟩,rfl,_⟩,hc⟩
    have hs := (selected_iff u.val).mp ((preservesSelected_iff z.prop.1).mp hc)
    obtain ⟨y,hy⟩ := (stabilizer_iff t s r c d u.val).mpr ⟨u.prop,hs⟩
    refine ⟨(y,z),?_,?_⟩
    · change matrix (onLines (normalMap t s r _ u.val)) z.val = _
      rw [← hy]
      rfl
    · rintro ⟨v,w⟩ hv
      change matrix (onLines (normalMap t s r _ u.val)) z.val =
        matrix (onLines (embed false t s r c d v.val)) w.val at hv
      rw [← merge_map] at hv
      have he := matrix_unique z.prop.1 hv
      refine Prod.ext (Subtype.ext (merge_injective t s r c d ?_)) (Subtype.ext he.2.symm)
      exact (normalMap_injective (onLines_injective he.1.symm)).trans hy.symm
  · rintro ⟨⟨u,z⟩,rfl,_⟩
    change (∃! x : realWeyl t s r (Fin c ⊕ Fin d) ×
          {z : LinesOf t s r (Fin c ⊕ Fin d) → ℂ // Torus z},
        matrix (onLines (embed false t s r c d u.val)) z.val =
          matrix (onLines (normalMap t s r _ x.1.val)) x.2.val) ∧
      PreservesSelected (matrix (onLines (embed false t s r c d u.val)) z.val)
    rw [← merge_map]
    let y := merge t s r c d u.val
    have hy := (stabilizer_iff t s r c d y).mp ⟨u,rfl⟩
    refine ⟨⟨(⟨y,hy.1⟩,z),rfl,?_⟩,(preservesSelected_iff z.prop.1).mpr
      ((selected_iff y).mpr hy.2)⟩
    rintro ⟨v,w⟩ hv
    have he := matrix_unique z.prop.1 hv
    exact Prod.ext (Subtype.ext (normalMap_injective (onLines_injective he.1.symm)))
      (Subtype.ext he.2.symm)

end BMSZ.Counting.Wreath.TypeD.Lines
