import CombUnipotent.Annihilator.TensorProof

/-! # Right multiplication on the associated graded of a filtered algebra -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open BMSZ.Theory.MixedBound BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Module
open scoped Classical

namespace RightSymbol
variable {R : Type} [Ring R] [Algebra ℂ R] (B : Filtered R)
  {r : R} {k : ℕ} (hr : r ∈ B.V ^ k)

include hr in
theorem level_mul (n : ℕ) (x : R) (hx : x ∈ level B (n-k)) :
    x * r ∈ level B n := by
  by_cases h : n ≤ k
  · rw [Nat.sub_eq_zero_of_le h,level,Submodule.mem_bot] at hx
    rw [hx,zero_mul]
    exact Submodule.zero_mem _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ n by omega)
  rw [show k+1+j-k = j+1 by omega,level] at hx
  rw [show k+1+j = j+k+1 by omega,level,pow_add]
  exact Submodule.mul_mem_mul hx hr

/-- Degree zero sections vanish, so truncated subtraction handles the
whole initial segment of the shifted sequence. -/
def shift (hr : r ∈ B.V ^ k) : Module.End ℂ (filtration B).sections where
  toFun x := ⟨fun i ↦ x.val (i-k) * r,by
    obtain ⟨m,hm⟩ := x.prop.2
    exact ⟨fun i ↦ level_mul B hr i _ (x.prop.1 _),m+k,fun i hi ↦ by
      dsimp only
      rw [hm _ (by omega),zero_mul]⟩⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ add_mul ..)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ smul_mul_assoc ..)

theorem lower : (filtration B).lower ≤ (filtration B).lower.comap (shift B hr) := by
  intro x hx i
  change x.val (i+1-k) * r ∈ level B i
  by_cases h : k ≤ i
  · rw [show i+1-k = i-k+1 by omega]
    exact level_mul B hr i _ (hx _)
  rw [show i+1-k = 0 by omega,(filtration B).degree_zero,zero_mul]
  exact Submodule.zero_mem _

def linear (hr : r ∈ B.V ^ k) : Module.End ℂ (filtration B).Gr :=
  (filtration B).lower.mapQ _ (shift B hr) (lower B hr)

theorem symbols (a : Coordinate B.V) (z : (filtration B).Gr) :
    linear B hr ((filtration B).symbol a z) = (filtration B).symbol a (linear B hr z) := by
  obtain ⟨x,rfl⟩ := (filtration B).lower.mkQ_surjective z
  apply congrArg (filtration B).lower.mkQ
  apply Subtype.ext
  funext i
  change ((filtration B).shift a x).val (i-k) * r = ((filtration B).shift a (shift B hr x)).val i
  cases i with
  | zero => simp
  | succ n =>
    by_cases h : k ≤ n
    · rw [show n+1-k = n-k+1 by omega]
      exact mul_assoc _ _ _
    rw [show n+1-k = 0 by omega,(filtration B).degree_zero,zero_mul]
    change 0 = (filtration B).act a (x.val (n-k) * r)
    rw [Nat.sub_eq_zero_of_le (by omega),(filtration B).degree_zero,zero_mul,map_zero]

def induced (hr : r ∈ B.V ^ k) : Module.End (Poly B.V) (filtration B).Gr where
  toFun := linear B hr
  map_add' := map_add _
  map_smul' _ _ := Symbol.intertwine _ (filtration B).commute _ (filtration B).commute
    (linear B hr) (symbols B hr) _ _

theorem unit : induced B hr (identity_symbol B) = (filtration B).term (k+1) ⟨r,hr⟩ := by
  apply congrArg (filtration B).lower.mkQ
  apply Subtype.ext
  funext i
  change (if i-k = 1 then (1 : R) else 0) * r = if i = k+1 then r else 0
  split_ifs <;> first | omega | exact one_mul _ | exact zero_mul _

variable {I J K : TwoSidedIdeal R}
  (prod : ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K)
include prod

theorem maps (hj : r ∈ J) (z : (filtration B).Gr) (h : z ∈ graded_ideal B I.asIdeal) :
    induced B hr z ∈ graded_ideal B K.asIdeal := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨shift B hr x,fun n ↦ prod _ (hx (n-k)) r hj,rfl⟩

theorem product {p q : Poly B.V}
    (hp : p • identity_symbol B ∈ graded_ideal B I.asIdeal)
    (hq : q • identity_symbol B ∈ graded_ideal B J.asIdeal) :
    (p*q) • identity_symbol B ∈ graded_ideal B K.asIdeal := by
  rw [mul_smul]
  obtain ⟨x,hx,he⟩ := hq
  obtain ⟨N,hN⟩ := x.prop.2
  rw [← he,(filtration B).expand x N hN,Finset.smul_sum]
  apply Submodule.sum_mem
  rintro (_|n) _
  · have hz : (⟨x.val 0,x.prop.1 0⟩ : (filtration B).space 0) = 0 :=
      Subtype.ext ((filtration B).degree_zero x)
    rw [hz,map_zero,smul_zero]
    exact Submodule.zero_mem _
  have hn : x.val (n+1) ∈ B.V ^ n := x.prop.1 (n+1)
  rw [← unit B hn,← map_smul]
  exact maps B hn prod (hx _) _ hp

end RightSymbol
end BMSZ.Counting.Continuation.AV
