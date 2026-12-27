import CombUnipotent.Analysis.Haar
import CombUnipotent.Analysis.Parameters

/-!
# Restricted root data and the Cartan density in all six types

The external inputs are the restricted root table and the Cartan integration
formula. The calculation below starts with the three kinds of roots and their
multiplicities, before the half-sum or a bound for the density is known.
-/

noncomputable section
namespace BMSZ.Analysis.RootDensity
open Real Finset

/-- Dimensions p,q refer to the complex grading, so they are both even in C*. -/
def Valid (s : Kind) (p q : ℕ) : Prop :=
  match s with
  | .B => (p+q)%2 = 1
  | .D => (p+q)%2 = 0
  | .C | .M | .Dstar => p = q
  | .Cstar => p%2 = 0 ∧ q%2 = 0

structure Signature where
  kind : Kind
  p : ℕ
  q : ℕ
  valid : Valid kind p q

namespace Signature
variable (R : Signature)

def dim := R.p + R.q

def rank : ℕ :=
  match R.kind with
  | .B | .D => min R.p R.q
  | .C | .M => R.p
  | .Cstar => min (R.p/2) (R.q/2)
  | .Dstar => R.p/2

/-- Multiplicity of each of the two roots eᵢ ± eⱼ, for i < j. -/
def pair : ℕ :=
  match R.kind with
  | .Cstar | .Dstar => 4
  | _ => 1

/-- Multiplicity of eᵢ. Zero multiplicity omits this root. -/
def short : ℕ :=
  match R.kind with
  | .B | .D => (R.p - R.q) + (R.q - R.p)
  | .C | .M => 0
  | .Cstar => 4 * ((R.p/2 - R.q/2) + (R.q/2 - R.p/2))
  | .Dstar => 4 * (R.p%2)

/-- Multiplicity of 2eᵢ. -/
def long : ℕ :=
  match R.kind with
  | .B | .D => 0
  | .C | .M | .Dstar => 1
  | .Cstar => 3

/-- Multiplicity of each signed nonzero weight in the defining space. -/
def copies : ℕ :=
  match R.kind with
  | .Cstar | .Dstar => 2
  | _ => 1

def zeroWeights := R.dim - 2 * R.copies * R.rank

theorem copies_eq : (R.copies : ℝ) = R.kind.mult := by
  unfold copies
  cases R.kind <;> norm_num [Kind.mult]

theorem weight_bound : 2 * R.copies * R.rank ≤ R.dim := by
  obtain ⟨s,p,q,h⟩ := R
  cases s <;> unfold Valid at h <;> simp only [rank,dim,copies] <;> omega

/-- Off-diagonal roots count tensor pairs. On the diagonal one takes an
exterior square in orthogonal type and a symmetric square in symplectic type. -/
theorem multiplicities :
    R.pair = R.copies ^ 2 ∧ R.short = R.copies * R.zeroWeights ∧
    R.long = Nat.choose (if R.kind = .B ∨ R.kind = .D ∨ R.kind = .Dstar
      then R.copies else R.copies + 1) 2 := by
  obtain ⟨s,p,q,h⟩ := R
  cases s <;> unfold Valid at h <;>
    norm_num [pair,short,long,zeroWeights,dim,rank,copies,Nat.choose] <;> omega

theorem rank_bound : 2 * R.rank ≤ R.dim := by
  obtain ⟨s,p,q,h⟩ := R
  cases s <;> unfold Valid at h <;> simp only [rank,dim] <;> omega

theorem pair_eq : (R.pair : ℝ) = R.kind.beta := by
  unfold pair
  cases R.kind <;> norm_num [Kind.beta,Kind.mult]

/-- The constant coefficient of the weighted root sum, before subtracting the
twice-index term. The subtraction is in the reals, including when rank is zero. -/
theorem offset :
    2 * (R.pair : ℝ) * (R.rank - 1 : ℝ) + R.short + 2 * R.long =
      R.kind.mult * R.kind.nu R.dim := by
  obtain ⟨s,p,q,h⟩ := R
  cases s <;> unfold Valid at h <;> simp only [short,long,rank,pair,dim,Kind.mult,Kind.nu]
  · have he : 2 * min p q + ((p-q) + (q-p)) = p+q := by omega
    have hr := congrArg Nat.cast (α := ℕ) (β := ℝ) he
    push_cast at hr ⊢
    linarith
  · subst q
    push_cast
    ring
  · have he : 2 * min p q + ((p-q) + (q-p)) = p+q := by omega
    have hr := congrArg Nat.cast (α := ℕ) (β := ℝ) he
    push_cast at hr ⊢
    linarith
  · subst q
    push_cast
    ring
  · have he : 8 * min (p/2) (q/2) + 4 * ((p/2-q/2)+(q/2-p/2)) = 2 * (p+q) := by omega
    have hr := congrArg Nat.cast (α := ℕ) (β := ℝ) he
    push_cast at hr ⊢
    linarith
  · have he : 8 * (p/2) + 4 * (p%2) = 2 * (p+q) := by omega
    have hr := congrArg Nat.cast (α := ℕ) (β := ℝ) he
    push_cast at hr ⊢
    linarith

/-- Includes the signed final coordinate for split D. Pair roots constrain every
non-final coordinate to be nonnegative even on that chamber. -/
def chamber : Set (Coord R.rank) := {t |
  (∀ i j, i < j → |t j| ≤ t i) ∧
  (∀ i, 0 ≤ t i ∨ R.kind = .D ∧ R.p = R.q)}

/-- Weighted sum of the individual restricted positive roots, indexed from zero. -/
def rootSum (t : Coord R.rank) : ℝ :=
  ∑ i, ((∑ j ∈ Ioi i, ((R.pair : ℝ) * (t i + t j) + R.pair * (t i - t j))) +
    R.short * t i + R.long * (2 * t i))

/-- Pair roots give twice the i-coordinate for each later j. -/
theorem row (t : Coord R.rank) (i : Fin R.rank) :
    (∑ j ∈ Ioi i, ((R.pair : ℝ) * (t i + t j) + R.pair * (t i - t j))) +
      R.short * t i + R.long * (2 * t i) =
    (R.kind.mult * R.kind.nu R.dim - 2 * R.kind.beta * (i.val : ℝ)) * t i := by
  have h (j : Fin R.rank) : (R.pair : ℝ) * (t i + t j) + R.pair * (t i - t j) =
      2 * R.pair * t i := by ring
  have hi := i.isLt
  simp_rw [h]
  rw [sum_const,nsmul_eq_mul,Fin.card_Ioi,Nat.cast_sub (by omega : i.val ≤ R.rank-1),
    Nat.cast_sub (by omega : 1 ≤ R.rank),Nat.cast_one,← R.offset,← R.pair_eq]
  ring

/-- If a coordinate is negative then its coefficient is zero. This covers the
last coordinate of the split D chamber, even at rank one. -/
theorem negative_coeff (t : Coord R.rank) (ht : t ∈ R.chamber)
    (i : Fin R.rank) (hi : ¬ 0 ≤ t i) :
    R.kind.mult * R.kind.nu R.dim - 2 * R.kind.beta * (i.val : ℝ) = 0 := by
  obtain ⟨hs,hpq⟩ := (ht.2 i).resolve_left hi
  have he : R.rank = i.val + 1 := by
    by_contra hn
    have hu := i.isLt
    let j : Fin R.rank := ⟨i.val+1,by omega⟩
    have hij : i < j := Nat.lt_succ_self _
    exact hi ((abs_nonneg _).trans (ht.1 i j hij))
  have hs' : R.short = 0 := by simp [short,hs,hpq]
  have hl : R.long = 0 := by simp [long,hs]
  have he' : (R.rank : ℝ) = i.val + (1 : ℝ) := by exact_mod_cast he
  rw [← R.offset,← R.pair_eq,hs',hl,he']
  push_cast
  ring

/-- The standard rho formula is deduced from the root multiplicities. -/
theorem sum_eq (t : Coord R.rank) (ht : t ∈ R.chamber) :
    R.rootSum t = 2 * rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t := by
  unfold rootSum rho mass moment Kind.alpha
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [R.row]
  by_cases h : 0 ≤ t i
  · rw [abs_of_nonneg h]
    ring
  · have hz := R.negative_coeff t ht i h
    rw [hz,zero_mul]
    linear_combination -|t i| * hz

/-- Apply a scalar function to each positive root before multiplying,
with the given multiplicities. A zero multiplicity contributes one on every wall. -/
def rootProd (f : ℝ → ℝ) (t : Coord R.rank) : ℝ :=
  ∏ i, ((∏ j ∈ Ioi i, (f (t i + t j) ^ R.pair * f (t i - t j) ^ R.pair)) *
    f (t i) ^ R.short * f (2 * t i) ^ R.long)

theorem exp_product (t : Coord R.rank) : R.rootProd exp t = exp (R.rootSum t) := by
  simp only [rootProd,rootSum,Real.exp_sum,Real.exp_add,Real.exp_natCast_mul]

private theorem sinh_power {x : ℝ} {m : ℕ} (h : 0 ≤ x ∨ m = 0) :
    0 ≤ sinh x ^ m ∧ sinh x ^ m ≤ exp x ^ m := by
  rcases h with h | rfl
  · have hp : 0 ≤ sinh x := by
      rw [Real.sinh_eq]
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
    have hu : sinh x ≤ exp x := by
      rw [Real.sinh_eq]
      linarith [Real.exp_pos x,Real.exp_pos (-x)]
    exact ⟨pow_nonneg hp _,pow_le_pow_left₀ hp hu _⟩
  · simp

private theorem times {x y X Y : ℝ} (h : 0 ≤ x ∧ x ≤ X) (k : 0 ≤ y ∧ y ≤ Y) :
    0 ≤ x * y ∧ x * y ≤ X * Y :=
  ⟨mul_nonneg h.1 k.1,mul_le_mul h.2 k.2 k.1 (h.1.trans h.2)⟩

private theorem multiply {ι : Type*} (I : Finset ι) {f g : ι → ℝ}
    (h : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ g i) :
    0 ≤ ∏ i ∈ I, f i ∧ (∏ i ∈ I, f i) ≤ ∏ i ∈ I, g i :=
  ⟨prod_nonneg (fun i hi ↦ (h i hi).1),
    prod_le_prod₀ (fun i hi ↦ (h i hi).1) (fun i hi ↦ (h i hi).2)⟩

/-- This comparison uses non-strict inequalities and needs no regularity
assumption on the Cartan coordinate. -/
theorem product_bound (t : Coord R.rank) (ht : t ∈ R.chamber) :
    0 ≤ R.rootProd sinh t ∧ R.rootProd sinh t ≤ R.rootProd exp t := by
  apply multiply
  intro i _
  have hi : 0 ≤ t i ∨ (R.short = 0 ∧ R.long = 0) := by
    rcases ht.2 i with h | ⟨hs,hpq⟩
    · exact .inl h
    · exact .inr (by simp [short,long,hs,hpq])
  apply times
  · apply times
    · apply multiply
      intro j hj
      obtain ⟨h₁,h₂⟩ := abs_le.mp (ht.1 i j (mem_Ioi.mp hj))
      exact times (sinh_power (.inl (by linarith))) (sinh_power (.inl (by linarith)))
    · exact sinh_power (hi.imp_right And.left)
  · exact sinh_power (hi.imp (fun h ↦ by linarith) And.right)

/-- The chamber is closed, including its Weyl walls. -/
theorem closed : IsClosed R.chamber := by
  have he : R.chamber =
      (⋂ i, ⋂ j, ⋂ _ : i < j, {t : Coord R.rank | |t j| ≤ t i}) ∩
        (⋂ i, {t : Coord R.rank | 0 ≤ t i ∨ R.kind = .D ∧ R.p = R.q}) := by
    ext t
    simp only [chamber,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
  rw [he]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_iInter fun _ ↦ isClosed_le (continuous_apply j).abs (continuous_apply i))
    (isClosed_iInter fun i ↦ ?_)
  by_cases h : R.kind = .D ∧ R.p = R.q
  · simp [h]
  · simp only [h,or_false]
    exact isClosed_le continuous_const (continuous_apply i)

/-- The Cartan density with an arbitrary constant of Haar normalization. -/
def jacobian (C : ℝ) : Coord R.rank → ℝ :=
  R.chamber.indicator (fun t ↦ C * R.rootProd sinh t)

theorem measurable (C : ℝ) : Measurable (R.jacobian C) := by
  have hc : Continuous (R.rootProd sinh) := by
    unfold rootProd
    fun_prop
  exact (continuous_const.mul hc).measurable.indicator R.closed.measurableSet

/-- The Cartan density upper bound follows from the exact restricted root product. -/
def density {C : ℝ} (hC : 0 < C) :
    Density R.kind.alpha R.kind.beta (R.kind.nu R.dim) (R.jacobian C) where
  C := C
  pos := hC
  nonneg t := by
    by_cases ht : t ∈ R.chamber
    · rw [jacobian,Set.indicator_of_mem ht]
      exact mul_nonneg hC.le (R.product_bound t ht).1
    · rw [jacobian,Set.indicator_of_notMem ht]
  upper t := by
    by_cases ht : t ∈ R.chamber
    · rw [jacobian,Set.indicator_of_mem ht,← R.sum_eq t ht,← R.exp_product]
      exact mul_le_mul_of_nonneg_left (R.product_bound t ht).2 hC.le
    · rw [jacobian,Set.indicator_of_notMem ht]
      exact (mul_pos hC (exp_pos _)).le

/-- Direct use with a separately named Jacobian in the Cartan formula. -/
def density_of_eq {C : ℝ} (hC : 0 < C) {J : Coord R.rank → ℝ}
    (hj : ∀ t, J t = R.jacobian C t) :
    Density (R.kind.mult / 2) (R.kind.mult ^ 2) (R.kind.nu R.dim) J := by
  rw [funext hj]
  exact R.density hC

/-- Empty root product and full chamber in real rank zero. -/
theorem zero_rank (hz : R.rank = 0) (C : ℝ) (t : Coord R.rank) :
    R.jacobian C t = C ∧ R.rootSum t = 0 := by
  have he : IsEmpty (Fin R.rank) := by rw [hz]; infer_instance
  have ht : t ∈ R.chamber := ⟨fun i ↦ isEmptyElim i,fun i ↦ isEmptyElim i⟩
  simp [jacobian,Set.indicator_of_mem ht,rootProd,rootSum]

/-- Arbitrary measurable subchambers are also permitted. In particular the
disconnected orthogonal group can use only the nonnegative half of split D. -/
def restricted (S : Set (Coord R.rank)) (C : ℝ) : Coord R.rank → ℝ :=
  S.indicator (fun t ↦ C * R.rootProd sinh t)

theorem restricted_eq {S : Set (Coord R.rank)} (hs : S ⊆ R.chamber) (C : ℝ) :
    R.restricted S C = S.indicator (R.jacobian C) := by
  funext t
  by_cases h : t ∈ S
  · simp only [restricted,jacobian,Set.indicator_of_mem h,Set.indicator_of_mem (hs h)]
  · simp only [restricted,Set.indicator_of_notMem h]

def restrictedDensity {S : Set (Coord R.rank)} (hs : S ⊆ R.chamber) {C : ℝ} (hc : 0 < C) :
    Density R.kind.alpha R.kind.beta (R.kind.nu R.dim) (R.restricted S C) where
  C := C
  pos := hc
  nonneg t := by
    rw [R.restricted_eq hs]
    by_cases h : t ∈ S
    · rw [Set.indicator_of_mem h]
      exact (R.density hc).nonneg t
    · rw [Set.indicator_of_notMem h]
  upper t := by
    rw [R.restricted_eq hs]
    by_cases h : t ∈ S
    · rw [Set.indicator_of_mem h]
      exact (R.density hc).upper t
    · rw [Set.indicator_of_notMem h]
      exact (mul_pos hc (exp_pos _)).le

open MeasureTheory

/-- Build the exact Cartan interface from the external radial integration
formula for the raw hyperbolic sine product. Measurability is derived. -/
def cartan {G : Type*} [MeasurableSpace G] {dg : Measure G}
    {S : Set (Coord R.rank)} (hs : S ⊆ R.chamber) (hm : MeasurableSet S)
    (C : ℝ) (t : G → Coord R.rank)
    (h : ∀ f : Coord R.rank → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
      (∫⁻ g, ENNReal.ofReal (f (t g)) ∂dg) =
        ∫⁻ x, ENNReal.ofReal (f x * R.restricted S C x)) :
    Cartan dg (R.restricted S C) where
  coord := t
  meas := by rw [R.restricted_eq hs]; exact (R.measurable C).indicator hm
  formula := h

/-- All Cartan density data for a bounded input on the source. -/
def input {S : Set (Coord R.rank)} (hs : S ⊆ R.chamber) {C : ℝ} (hc : 0 < C)
    {Ξ U : Coord R.rank → ℝ} {μ : ℝ}
    (H : HC R.kind.alpha R.kind.beta (R.kind.nu R.dim) Ξ)
    (hu : ∀ t, 0 ≤ U t) (h : IsBounded R.kind.mult μ Ξ U) :
    Input R.kind.mult R.kind.beta (R.kind.nu R.dim) μ Ξ (R.restricted S C) U where
  hc := by have := R.kind.alpha_pos; unfold Kind.alpha at this; linarith
  H := H
  jac := R.restrictedDensity hs hc
  nonneg := hu
  bounded := h

end Signature
end BMSZ.Analysis.RootDensity
