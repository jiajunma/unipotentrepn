import CombUnipotent.Cartans.RealParameterReturn

/-!
# Isolating terms of a coherent family by virtual tensor products

The ambient group H acts linearly on tensor weights. Only G acts on the
parameter coset. A regular ray separates all *distinct* translates of any
target, including a singular target, outside a finite set of indices.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall RealTorus.Coherent
open scoped Classical

variable {G H L V : Type} [Group G] [Group H] [AddCommGroup L]
  [AddCommGroup V] [Module ℂ V] {A : Coset G L} {ρ : Representation ℂ G V}

/-- Extension of the linear part of the integral action to the full Weyl group.
A may also be the action of the full lattice stabilizer for the cutoff argument. -/
structure Weights (A : Coset G L) (H : Type) [Group H] where
  incl : G →* H
  lin : H → L →+ L
  one (x) : lin 1 x = x
  mul (g h x) : lin (g*h) x = lin g (lin h x)
  agree (g x) : lin (incl g) x = A.linear g x

namespace Weights
variable (B : Weights A H) (μ η : L)

/-- Only the *points* have to agree. A stabilizer at μ is allowed. -/
def Separates : Prop :=
  ∀ u v w, B.lin w (A.act u μ - η) = A.act v μ - η → A.act u μ = A.act v μ

/-- A regular integral direction in a torsion-free weight lattice. -/
def Ray (d : L) : Prop :=
  ∀ w ≠ 1, Function.Injective fun n : ℕ ↦ n • (B.lin w d - d)

variable [Finite G] [Finite H]

theorem finite_bad (d : L) (hd : B.Ray d) :
    {n : ℕ | ¬ B.Separates μ (η + n • d)}.Finite := by
  let bad (p : G × G × H) := {n : ℕ |
    A.act p.1 μ ≠ A.act p.2.1 μ ∧
      B.lin p.2.2 (A.act p.1 μ - (η + n • d)) = A.act p.2.1 μ - (η + n • d)}
  have h (p : G × G × H) : (bad p).Finite := by
    refine Set.Subsingleton.finite ?_
    rintro n ⟨hne,hn⟩ m ⟨_,hm⟩
    have hw : p.2.2 ≠ 1 := by
      intro he
      rw [he,B.one] at hn
      exact hne (sub_left_inj.mp hn)
    apply hd _ hw
    simp only [map_sub,map_add,map_nsmul] at hn hm
    have aux (a b c d e f : L) (k : ℕ)
        (he : a - (b + k • c) = d - (e + k • f)) :
        k • (c - f) = a - b - (d - e) := by
      have hz := sub_eq_zero.mpr he
      calc
        _ = a - b - (d - e) - ((a - (b + k • c)) - (d - (e + k • f))) := by
          rw [smul_sub]
          abel
        _ = _ := by rw [hz,sub_zero]
    exact (aux _ _ _ _ _ _ _ hn).trans (aux _ _ _ _ _ _ _ hm).symm
  refine (Set.finite_iUnion h).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq, Separates] at hn
  push Not at hn
  obtain ⟨u,v,w,he,hne⟩ := hn
  exact Set.mem_iUnion.mpr ⟨(u,v,w),hne,he⟩

theorem common (ν d : L) (hd : B.Ray d) :
    ∃ n : ℕ, B.Separates μ (η + n • d) ∧ B.Separates ν (η + n • d) := by
  obtain ⟨n,hn⟩ := ((B.finite_bad μ η d hd).union (B.finite_bad ν η d hd)).exists_notMem
  exact ⟨n,not_not.mp (fun h ↦ hn (Or.inl h)),not_not.mp (fun h ↦ hn (Or.inr h))⟩

end Weights

namespace Weights
variable [Fintype H] (B : Weights A H) {μ η : L}

/-- A Weyl orbit sum has each distinct weight once. -/
def orbit (x : L) : Finset L := Finset.univ.image fun w ↦ B.lin w x

theorem self (x : L) : x ∈ B.orbit x :=
  Finset.mem_image.mpr ⟨1,Finset.mem_univ _,B.one _⟩

theorem forward (h : B.Separates μ η) (g w : G) {β : L}
    (hβ : β ∈ B.orbit (A.act g μ - η)) (he : η + β = A.act w μ) :
    η + β = A.act g μ := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hβ
  exact he.trans (h g w u (by rw [← he,add_sub_cancel_left])).symm

theorem move (u : G) (x y : L) :
    A.linear u (x-y) = A.act u x - A.act u y := by
  have he := A.translate u y (x-y)
  rw [add_sub_cancel] at he
  rw [eq_sub_iff_add_eq,add_comm,← he]

/-- Dual weights reverse the translate. This fixes the inverse in (3.1). -/
theorem backward (h : B.Separates μ η) (reg : Function.Injective fun u ↦ A.act u μ)
    (g w : G) {β : L} (hβ : β ∈ B.orbit (η - A.act g μ)) (he : μ + β = A.act w η) :
    μ + β = A.act g⁻¹ η := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hβ
  have he' : B.lin u (η - A.act g μ) = A.act w η - μ := by
    rw [← he, add_sub_cancel_left]
  have hg : g = w⁻¹ := by
    apply reg
    apply h _ _ (B.incl w⁻¹ * u)
    rw [B.mul, B.agree, ← neg_sub η, map_neg, he', map_neg, move, ← A.mul, inv_mul_cancel,
      A.one, neg_sub]
  rw [he,hg,inv_inv]

/-- On reversing a shift to a singular parameter the hits form an
entire stabilizer coset. These are distinct weights at the regular end. -/
theorem reverse_iff (h : B.Separates μ η) (g u : G) :
    A.act u⁻¹ η - μ ∈ B.orbit (η - A.act g μ) ↔ A.act u μ = A.act g μ := by
  constructor
  · intro hb
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp hb
    apply Eq.symm
    apply h _ _ (B.incl u * w)
    rw [B.mul,B.agree,← neg_sub η,map_neg,hw,map_neg,move,← A.mul,mul_inv_cancel,A.one,neg_sub]
  · intro e
    refine Finset.mem_image.mpr ⟨B.incl u⁻¹,Finset.mem_univ _,?_⟩
    rw [B.agree,← e,move,← A.mul,inv_mul_cancel,A.one]

end Weights

variable {P : Chart A ρ}

/-- An expression of an orbit sum in genuine tensor characters, by subtraction
of highest weights. Its coefficients are allowed to have signs. -/
structure Virtual (P : Chart A ρ) (s : Finset L) where
  n : ℕ
  tensor : Fin n → P.equations.F
  coeff : Fin n → ℂ
  character (f : L → P.U) :
    ∑ i, coeff i • ((P.equations.weights (tensor i)).map f).sum = ∑ β ∈ s, f β

/-- Projection to a generalized central character. The kill condition uses
the orbit in the given lattice coset, which can have a stabilizer. -/
structure BlockProjection (P : Chart A ρ) (μ : L) where
  pr : P.U →ₗ[ℂ] P.U
  keep : ∀ x ∈ P.equations.block μ, pr x = x
  kill : ∀ ν, (∀ w, ν ≠ A.act w μ) → ∀ x ∈ P.equations.block ν, pr x = 0

namespace Virtual

variable {s : Finset L} {μ η : L} (T : Virtual P s)

def op : P.U →ₗ[ℂ] P.U := ∑ i, T.coeff i • P.equations.tensor (T.tensor i)

theorem action (ν : L) (x : V) :
    T.op (P.value ν x) = ∑ β ∈ s, P.value (ν + β) x := by
  simp only [op,LinearMap.sum_apply,LinearMap.smul_apply,Chart.recursion]
  exact T.character _

theorem preserves (U : Submodule ℂ P.U)
    (ht : ∀ F, ∀ z ∈ U, P.equations.tensor F z ∈ U) {x : P.U} (hx : x ∈ U) :
    T.op x ∈ U := by
  simp only [op,LinearMap.sum_apply,LinearMap.smul_apply]
  exact U.sum_mem fun i _ ↦ U.smul_mem _ (ht _ _ hx)

/-- Isolate one term of the coherent equation. Distinct weights occur once. -/
theorem isolate (E : BlockProjection P μ) (ν : L) (g : G)
    (hit : A.act g μ - ν ∈ s)
    (unique : ∀ w β, β ∈ s → ν + β = A.act w μ → ν + β = A.act g μ) (x : V) :
    E.pr (T.op (P.value ν x)) = P.value (A.act g μ) x := by
  rw [T.action,map_sum,Finset.sum_eq_single_of_mem _ hit, add_sub_cancel]
  · apply E.keep
    rw [← P.stable.block g μ]
    exact (P.equations.evaluation _ (P.equiv x)).property
  · intro β hβ hne
    refine E.kill _ (fun w h ↦ hne ?_) _ (P.equations.evaluation _ (P.equiv x)).property
    rw [← unique w β hβ h,add_sub_cancel_left]

theorem fibre_sum [Fintype G] [Fintype H] {B : Weights A H} (E : BlockProjection P η)
    (h : B.Separates μ η) (reg : Function.Injective fun w ↦ A.act w η)
    (g : G) (F : Virtual P (B.orbit (η - A.act g μ))) (x : V) :
    E.pr (F.op (P.value μ x)) = ∑ u with A.act u μ = A.act g μ, P.value η (ρ u x) := by
  let f := fun u : G ↦ A.act u⁻¹ η - μ
  let hits := Finset.univ.filter fun u ↦ A.act u μ = A.act g μ
  have hinj : Function.Injective f := fun _ _ he ↦
    inv_injective (reg (sub_left_inj.mp he))
  have sub : hits.image f ⊆ B.orbit (η - A.act g μ) := by
    intro β hβ
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hβ
    exact (B.reverse_iff h g u).mpr (Finset.mem_filter.mp hu).2
  rw [F.action,map_sum,← Finset.sum_subset sub,Finset.sum_image hinj.injOn]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Chart.action,show μ + f u = A.act u⁻¹ η by dsimp [f]; abel]
    apply E.keep
    rw [← P.stable.block u⁻¹ η]
    exact (P.equations.evaluation _ (P.equiv x)).property
  · intro β hβ hn
    refine E.kill _ (fun w hw ↦ hn ?_) _ (P.equations.evaluation _ (P.equiv x)).property
    have he : f w⁻¹ = β := by dsimp [f]; rw [inv_inv,← hw,add_sub_cancel_left]
    refine Finset.mem_image.mpr ⟨w⁻¹,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,he⟩
    apply (B.reverse_iff h g w⁻¹).mp
    change f w⁻¹ ∈ _
    rwa [he]

end Virtual

end BMSZ.Counting.Continuation.AV
