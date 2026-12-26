import CombUnipotent.Specht.YoungSign

/-! # The first degree in the coordinate polynomial representation of the symmetric group -/

noncomputable section

namespace BMSZ.Counting.Labels
open Equiv SignedPerm Roots OAI.Saxl Finset
open scoped Classical
variable {P Q : YoungDiagram} {n m : ℕ}

open Representation

/-- Homogeneous polynomials as coefficient vectors indexed by their exponent tuples. -/
abbrev Mon (n : ℕ) (d : ℤ) := {a : Fin n → ℕ // ∑ i, (a i : ℤ) = d}

abbrev Forms (n : ℕ) (d : ℤ) := Mon n d → ℂ

variable {d : ℤ}

def pre (a : Mon n d) (g : Perm (Fin n)) : Mon n d :=
  ⟨a.val ∘ g,(Equiv.sum_comp g (fun i ↦ (a.val i : ℤ))).trans a.prop⟩

def polynomial (n : ℕ) (d : ℤ) : Representation ℂ (Perm (Fin n)) (Forms n d) where
  toFun g :=
    { toFun f a := f (pre a g)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem injective_exp (t : Tableau n P) {f : Forms n d}
    (h : ∀ g : columnGroup t, polynomial n d g.val f = signC g.val • f)
    (a : Mon n d) (ha : f a ≠ 0) :
    Function.Injective (fun i ↦ (a.val i,(t i).val.2)) := by
  intro i j he
  obtain ⟨hr,hc⟩ := Prod.mk.inj he
  by_contra hij
  let g : columnGroup t :=
    ⟨Equiv.swap i j,fun k ↦ apply_swap_eq_self (v := fun l ↦ (t l).val.2) hc k⟩
  have hm : pre a g.val = a :=
    Subtype.ext (funext fun k ↦ apply_swap_eq_self (v := a.val) hr k)
  have hn : signC g.val = -1 := by simp [g,Perm.sign_swap hij]
  have h₁ : f (pre a g.val) = signC g.val • f a := congrFun (h g) a
  rw [hm,hn,neg_one_smul] at h₁
  exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ha) (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h₁)

theorem distinct_exp (t : Tableau n P) (a : Mon n d)
    (ha : Function.Injective (fun i ↦ (a.val i,(t i).val.2))) : rowMoment P ≤ d := by
  let w (z : ℕ × ℕ) : ℤ := 2 * (P.colLen z.2 : ℤ) - 2 * z.1 - 1
  have h := finset_signed_sum_le (univ.image (fun i ↦ (a.val i,(t i).val.2))) P.cells w
    (fun z hz ↦ by have := YoungDiagram.mem_iff_lt_colLen.mp hz; unfold w; omega)
    (fun z hz ↦ by have := mt YoungDiagram.mem_iff_lt_colLen.mpr hz; unfold w; omega)
  rw [sum_image ha.injOn,← tableau_sum t w] at h
  simp only [w,sum_sub_distrib,← mul_sum] at h
  have e : ∑ i, ((t i).val.1 : ℤ) = rowMoment P := tableau_sum t (fun c ↦ c.1)
  have := a.prop
  omega

theorem sign_degree (t : Tableau n P) {f : Forms n d} (hf : f ≠ 0)
    (h : ∀ g : columnGroup t, polynomial n d g.val f = signC g.val • f) :
    rowMoment P ≤ d := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hf
  exact distinct_exp t a (injective_exp t h a ha)

def insertWord (r : ℕ) (a : Mon n d) (f : WordSpace n r) : ℂ :=
  if h : ∀ i, a.val i < r then f (fun i ↦ ⟨a.val i,h i⟩) else 0

def fromWords (n r : ℕ) (d : ℤ) : (wordRep n r).IntertwiningMap (polynomial n d) where
  toFun f a := insertWord r a f
  map_add' f h := by funext a; simp [insertWord]; split <;> simp
  map_smul' c f := by funext a; simp [insertWord]
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    funext a
    change insertWord r a (wordRep n r g f) = insertWord r (pre a g) f
    have he : (∀ i, (pre a g).val i < r) ↔ ∀ i, a.val i < r :=
      ⟨fun h i ↦ by simpa [pre] using h (g.symm i),fun h i ↦ h (g i)⟩
    unfold insertWord
    split_ifs with h k k
    · rfl
    · exact (k (he.mpr h)).elim
    · exact (h (he.mp k)).elim
    rfl

def firstMon (t : Tableau n P) : Mon n (rowMoment P) :=
  ⟨fun i ↦ (t i).val.1,tableau_sum t (fun c ↦ c.1)⟩

theorem first_coeff (t : Tableau n P) :
    fromWords n (P.colLen 0) (rowMoment P) (polytabloid t) (firstMon t) = 1 := by
  change insertWord _ _ _ = _
  have h (i : Fin n) : (firstMon t).val i < P.colLen 0 := (rowWord t i).isLt
  rw [insertWord,dite_eq_left h]
  exact polytabloid_rowWord t

end BMSZ.Counting.Labels
