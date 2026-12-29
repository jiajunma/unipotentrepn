import CombUnipotent.Annihilator.PBW
import CombUnipotent.Theory.MixedBoundFilteredGrowth
import CombUnipotent.Theory.MixedBoundGrowthDrop

/-!
# Detecting the annihilator of a highest weight module in bounded degree

If the negative generators lower height by at least one and the roots have
height at most h, the adjoint action on F_k U has height in [-hk,hk].
Commutators of length greater than 2hk vanish there. This gives the needed
upper bound on the growth of U / Ann(M) without Goldie rank theory.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall BMSZ.Theory.Annihilator BMSZ.Theory.MixedBound Module
open scoped Classical Pointwise

variable {R 𝔤 A : Type} [Ring R] [Algebra ℂ R] [AddCommGroup 𝔤] [Module ℂ 𝔤]
  {P : PBW 𝔤 R} {M : Fibre R}

theorem prime {χ : BMSZ.Theory.TypeAPacket.Character R} {I : TwoSidedIdeal R}
    (h : PrimitiveAt χ I) : BMSZ.Theory.MixedBound.Prime I := by
  obtain ⟨_,M,hM,rfl⟩ := h
  constructor
  · intro ht
    obtain ⟨v,hv⟩ := @exists_ne _ hM.1 (0 : M.V)
    have ho : (1 : R) ∈ M.ann := by rw [ht]; trivial
    have he := mem.mp ho v
    rw [map_one] at he
    exact hv he
  · intro I J hi hj
    by_contra! hn
    have hp : (I : Set R) * (J : Set R) ⊆ M.ann := by
      rintro _ ⟨u,hu,v,hv,rfl⟩
      exact hn u hu v hv
    exact (M.prime_step hM hp).elim hi.not_ge hj.not_ge

/-- Successively commute an operator past a word of negative generators. -/
def iter (f : A → R) (u : R) : List A → R
  | [] => u
  | a :: l => iter f (u * f a - f a * u) l

def word (f : A → R) (l : List A) : R := (l.map f).prod

theorem word_cons (f : A → R) (a : A) (l : List A) :
    word f (a :: l) = f a * word f l := by simp [word]

theorem short_commutators {f : A → R} {v : M.V} {u : R} {n : ℕ}
    (h : ∀ w : List A, w.length ≤ n → M.d u (M.d (word f w) v) = 0)
    (w : List A) (hw : w.length ≤ n) : M.d (iter f u w) v = 0 := by
  induction w generalizing n u with
  | nil =>
    have he := h [] (Nat.zero_le _)
    simpa [iter,word] using he
  | cons a l ih =>
    rw [List.length_cons] at hw
    rw [iter]
    refine ih (n := n-1) ?_ (by omega)
    intro m hm
    have he := h (a :: m) (by rw [List.length_cons]; omega)
    rw [word_cons,map_mul,mul_apply_eq_comp] at he
    rw [map_sub,map_mul,map_mul,LinearMap.sub_apply,mul_apply_eq_comp,
      mul_apply_eq_comp,he,h m (by omega),map_zero,sub_zero]

theorem kill_words {f : A → R} {v : M.V} {u : R}
    (h : ∀ w, M.d (iter f u w) v = 0) (l : List A) : M.d u (M.d (word f l) v) = 0 := by
  induction l generalizing u with
  | nil => simpa [iter,word] using h []
  | cons a l ih =>
    have he := ih (u := u * f a - f a * u) (fun w ↦ h (a :: w))
    rw [map_sub,map_mul,map_mul,LinearMap.sub_apply,mul_apply_eq_comp,
      mul_apply_eq_comp,ih h,map_zero,sub_zero] at he
    rw [word_cons,map_mul,mul_apply_eq_comp]
    exact he

/-- The only root-theoretic input in the degree estimate is the adjoint
height bound. For the zero root system a positive cost is harmless. -/
structure Highest (P : PBW 𝔤 R) (M : Fibre R) where
  v : M.V
  A : Type
  lower : A → R
  degree (a) : lower a ∈ P.filt.V
  cyclic : Submodule.span ℂ (Set.range fun l ↦ M.d (word lower l) v) = ⊤
  cost : ℕ
  height (k : ℕ) (u : R) (_ : u ∈ P.filt.V ^ k) (l : List A) :
    cost * k < l.length → iter lower u l = 0

namespace Highest
variable (Y : Highest P M)

def atVector : R →ₗ[ℂ] M.V where
  toFun r := M.d r Y.v
  map_add' r s := by rw [map_add]; rfl
  map_smul' t r := by rw [map_smul]; rfl

def piece (k : ℕ) : Submodule ℂ M.V := (P.filt.V ^ k).map Y.atVector

theorem finite_piece (k : ℕ) : FiniteDimensional ℂ (Y.piece k) :=
  Module.Finite.of_fg ((P.filt.fg.pow k).map _)

theorem word_mem (l : List Y.A) : word Y.lower l ∈ P.filt.V ^ l.length := by
  induction l with
  | nil =>
    simp only [word,List.map_nil,List.prod_nil,List.length_nil,pow_zero]
    exact Submodule.mem_one.mpr ⟨1,map_one _⟩
  | cons a l ih =>
    rw [word_cons,List.length_cons,pow_succ']
    exact Submodule.mul_mem_mul (Y.degree a) ih

theorem detect (k : ℕ) (u : R) (hu : u ∈ P.filt.V ^ k)
    (h : ∀ x ∈ Y.piece (Y.cost*k), M.d u x = 0) : u ∈ M.ann := by
  have hs : ∀ w : List Y.A, w.length ≤ Y.cost*k → M.d u (M.d (word Y.lower w) Y.v) = 0 :=
    fun w hw ↦ h _ ⟨_,pow_le_pow_right₀ P.filt.unit hw (Y.word_mem w),rfl⟩
  have hh (w : List Y.A) : M.d (iter Y.lower u w) Y.v = 0 := by
    rcases le_or_gt w.length (Y.cost*k) with he|he
    · exact short_commutators hs w he
    · rw [Y.height k u hu w he,map_zero]; rfl
  have he : ⊤ ≤ (M.d u).ker := by
    rw [← Y.cyclic]
    exact Submodule.span_le.mpr (by rintro _ ⟨l,rfl⟩; exact kill_words hh l)
  exact mem.mpr fun x ↦ he Submodule.mem_top

theorem acts (k m : ℕ) (u : R) (hu : u ∈ P.filt.V ^ k)
    (x : M.V) (hx : x ∈ Y.piece m) : M.d u x ∈ Y.piece (k+m) := by
  obtain ⟨w,hw,rfl⟩ := hx
  refine ⟨u*w,by rw [pow_add]; exact Submodule.mul_mem_mul hu hw,?_⟩
  change M.d (u*w) Y.v = M.d u (M.d w Y.v)
  rw [map_mul]; rfl

def action (k m : ℕ) :
    ↥(P.filt.V ^ k : Submodule ℂ R) →ₗ[ℂ] (Y.piece m →ₗ[ℂ] Y.piece (k+m)) where
  toFun u := (M.d u.val).restrict (Y.acts k m _ u.prop)
  map_add' u w := LinearMap.ext fun x ↦ Subtype.ext (by
    change M.d (u.val + w.val) x.val = _
    rw [map_add]; rfl)
  map_smul' t u := LinearMap.ext fun x ↦ Subtype.ext (by
    change M.d (t • u.val) x.val = _
    rw [map_smul]; rfl)

/-- The dimension of the truncated quotient is bounded by a rectangular
space of operators on two truncated pieces of the cyclic module. -/
theorem size_bound (k : ℕ) :
    size M.ann P.filt.V k ≤
      finrank ℂ (Y.piece (Y.cost*k)) * finrank ℂ (Y.piece (k+Y.cost*k)) := by
  let f := Y.action k (Y.cost*k)
  let q := (space M.ann).mkQ.domRestrict (P.filt.V ^ k)
  have h : f.ker ≤ q.ker := by
    intro u hu
    refine (Submodule.Quotient.mk_eq_zero _).mpr (Y.detect k u.val u.prop ?_)
    intro x hx
    exact congrArg Subtype.val (LinearMap.congr_fun (LinearMap.mem_ker.mp hu) ⟨x,hx⟩)
  have := Module.Finite.of_fg (P.filt.fg.pow k)
  have := Y.finite_piece (Y.cost*k)
  have := Y.finite_piece (k+Y.cost*k)
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := q.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono h
  have h₄ := Submodule.finrank_le f.range
  rw [finrank_linearMap] at h₄
  rw [size,image,← LinearMap.range_domRestrict]
  change finrank ℂ q.range ≤ _
  omega

/-- The Hilbert upper bound for the cyclic module at a given exponent. -/
def Upper (d : ℕ) : Prop := ∃ C : ℕ, ∀ n, finrank ℂ (Y.piece n) ≤ C * (n+1)^d

theorem growth {d : ℕ} (h : Y.Upper d) : Growth M.ann (2*d) := by
  obtain ⟨C,hC⟩ := h
  apply (growth_iff P.filt _ _).mpr
  have aux (m n : ℕ) (hm : m ≤ n+Y.cost*n) :
      finrank ℂ (Y.piece m) ≤ (C*(Y.cost+2)^d)*(n+1)^d := by
    rw [mul_assoc,← mul_pow]
    exact (hC m).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _))
  refine ⟨(C*(Y.cost+2)^d)^2,fun n ↦ (Y.size_bound n).trans ?_⟩
  rw [two_mul,pow_add,sq,mul_mul_mul_comm]
  exact Nat.mul_le_mul (aux _ n (by omega)) (aux _ n le_rfl)

end Highest

end BMSZ.Counting.Continuation.AV
