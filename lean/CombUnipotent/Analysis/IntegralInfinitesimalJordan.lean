import CombUnipotent.Orbit.JordanGraph
import CombUnipotent.Analysis.IntegralTangentOrbit

/-! # Splitting a first-order deformation of a nilpotent endomorphism -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T B : Module.End ℂ V}
  {xs : DualPart}

open BMSZ.Orbit.Jordan

def powerD (T B : Module.End ℂ V) : ℕ → Module.End ℂ V
  | 0 => 0
  | i+1 => B * T^i + T * powerD T B i

def Tangent (T B : Module.End ℂ V) : Prop :=
  ∀ n, ker (T^n) ≤ (range (T^n)).comap (powerD T B n)

structure Lift (T B : Module.End ℂ V) where
  H : ℕ → Submodule ℂ V
  head : ∀ n, Head T n (H n)
  offset : ℕ → Module.End ℂ V
  zero : ∀ n (x : H n), powerD T B (n+1) x + (T^(n+1)) (offset n x) = 0

theorem Tangent.lift (h : Tangent T B) : Nonempty (Lift T B) := by
  choose H hh using exists_head T
  choose s hs using fun n : ℕ ↦ ClassicalSpace.MomentTangent.inner_inverse (T^(n+1))
  refine ⟨H,hh,fun n ↦ -(s n).comp (powerD T B (n+1)),?_⟩
  intro n x
  have hm : powerD T B (n+1) x ∈ range (T^(n+1)) := h _ ((hh n).le x.prop)
  obtain ⟨u,hu⟩ := hm
  rw [LinearMap.neg_apply,LinearMap.comp_apply,← hu,map_neg,hs,add_neg_cancel]

namespace Lift
variable (D : Lift T B) {m : ℕ}

def row (n i : ℕ) : D.H n →ₗ[ℂ] V × V :=
  ((T^i).domRestrict (D.H n)).prod
    ((powerD T B i + T^i * D.offset n).domRestrict (D.H n))

def chain (n : ℕ) := ⨆ i ∈ Finset.range (n+1), range (D.row n i)

def graph (m : ℕ) := ⨆ n ∈ Finset.range m, D.chain n

theorem mem {n i : ℕ} (hn : n < m) (hi : i ≤ n) (x : D.H n) :
    ((T^i) x,powerD T B i x + (T^i) (D.offset n x)) ∈ D.graph m := by
  apply member_le (Finset.range m) D.chain (Finset.mem_range.mpr hn)
  apply member_le (Finset.range (n+1)) (fun i ↦ range (D.row n i)) (Finset.mem_range.mpr
    (Nat.lt_succ_iff.mpr hi))
  exact ⟨x,rfl⟩

theorem invariant (m : ℕ) : ∀ z ∈ D.graph m, (T z.1,B z.1 + T z.2) ∈ D.graph m := by
  change D.graph m ≤ (D.graph m).comap
    ((T.comp (LinearMap.fst ℂ V V)).prod ((B.comp (LinearMap.fst ℂ V V)) +
      T.comp (LinearMap.snd ℂ V V)))
  refine iSup₂_le fun n hn ↦ iSup₂_le fun i hi ↦ ?_
  rintro _ ⟨x,rfl⟩
  change (T ((T^i) x),B ((T^i) x)+T (powerD T B i x + (T^i) (D.offset n x))) ∈ D.graph m
  rw [map_add,← add_assoc,← mul_apply_eq_comp T (T^i),← mul_apply_eq_comp T (T^i),← pow_succ']
  change ((T^(i+1)) x,powerD T B (i+1) x + (T^(i+1)) (D.offset n x)) ∈ D.graph m
  rcases (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).lt_or_eq with h|rfl
  · exact D.mem (Finset.mem_range.mp hn) h x
  rw [mem_ker.mp ((D.head _).le x.prop),D.zero]
  exact (D.graph m).zero_mem

theorem left_onto (ht : T^m = 0) :
    Function.Surjective (FormGraph.left (D.graph m)) := by
  apply range_eq_top.mp
  apply spans D.head ht
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,D.invariant _ _ x.prop⟩,rfl⟩
  intro n hn x hx
  have hb := D.mem hn (Nat.zero_le _) ⟨x,hx⟩
  rw [pow_zero] at hb
  exact ⟨⟨_,hb⟩,rfl⟩

variable [FiniteDimensional ℂ V]

theorem dim_chain (n : ℕ) : finrank ℂ (D.chain n) ≤ (n+1) * finrank ℂ (D.H n) := by
  refine (dim_bound _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), finrank ℂ (D.H n) :=
      Finset.sum_le_sum (fun i _ ↦ finrank_range_le (D.row n i))
    _ = _ := by simp

theorem dim_graph (ht : T^m = 0) : finrank ℂ (D.graph m) ≤ finrank ℂ V := by
  refine (dim_bound _ _).trans ?_
  exact (Finset.sum_le_sum (fun n _ ↦ D.dim_chain n)).trans_eq (dimension D.head ht)

include D in
theorem split (ht : T^m = 0) : ∃ q : Module.End ℂ V, B = q*T - T*q := by
  let R := D.graph m
  have hl := D.left_onto ht
  have hd : finrank ℂ R = finrank ℂ V :=
    le_antisymm (D.dim_graph ht) (finrank_le_finrank_of_surjective hl)
  let l := LinearEquiv.ofBijective (FormGraph.left R)
    ⟨(injective_iff_surjective_of_finrank_eq_finrank hd).mpr hl,hl⟩
  let q := (FormGraph.right R).comp l.symm.toLinearMap
  have he (p : V × V) (hp : p ∈ R) : q p.1 = p.2 := by
    change FormGraph.right R (l.symm (l ⟨p,hp⟩)) = _
    rw [l.symm_apply_apply]
    rfl
  use q
  ext v
  obtain ⟨p,rfl⟩ := l.surjective v
  change B p.val.1 = q (T p.val.1) - T (q p.val.1)
  rw [he _ p.prop,show q (T p.val.1) = B p.val.1 + T p.val.2 from he _ (D.invariant _ _ p.prop),
    add_sub_cancel_right]

end Lift

theorem Tangent.commutator [FiniteDimensional ℂ V] (h : Tangent T B) (ht : IsNilpotent T) :
    ∃ q : Module.End ℂ V, B = q*T - T*q := by
  obtain ⟨m,hm⟩ := ht
  exact h.lift.some.split hm

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal
