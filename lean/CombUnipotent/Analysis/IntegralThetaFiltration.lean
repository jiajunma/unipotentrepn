import CombUnipotent.Analysis.IntegralThetaCycles

/-! # Computation along an arbitrary invariant filtration -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module

universe u
variable {S H B : Type*} [CommRing S] [AddCommGroup B] [PartialOrder B]

namespace Associated

variable {N : Type u} [AddCommGroup N] [Module S N]
  {t : H → N →+ N} {C : Associated.{u} S H B}

theorem step (ht : C.valid t) {U V : Submodule S N} (hu : Stable t U) (hv : Stable t V)
    (hle : V ≤ U) :
    C.value hu.restrict = C.value hv.restrict + C.value (hu.between hv).modulo := by
  let L := V.comap U.subtype
  have hk : (Submodule.inclusion hle).range = L.mkQ.ker := by
    rw [Submodule.ker_mkQ]
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.prop
    intro h
    exact ⟨⟨x.val,h⟩,rfl⟩
  exact (C.short (v := hv.restrict) (w := hu.restrict) (t := (hu.between hv).modulo)
    (Submodule.inclusion hle) L.mkQ (Submodule.inclusion_injective hle)
    L.mkQ_surjective hk (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (of_inclusion ht hu)).2.2

theorem telescope (ht : C.valid t) (P : ℕ → Submodule S N) (hs : ∀ n, Stable t (P n))
    (b : ℕ → B) (hstep : ∀ n, C.value (hs n).restrict = C.value (hs (n+1)).restrict + b n)
    (ho : P 0 = ⊤) (m : ℕ) (he : P m = ⊥) :
    C.value t = ∑ i ∈ Finset.range m, b i := by
  have hm : Subsingleton (P m) := by
    apply Subsingleton.intro
    intro x y
    exact Subtype.ext ((show x.val = 0 from he.le x.prop).trans
      (show y.val = 0 from he.le y.prop).symm)
  have eq (n : ℕ) :
      C.value t = C.value (hs n).restrict + ∑ i ∈ Finset.range n, b i := by
    induction n with
    | zero => rw [Finset.range_zero,Finset.sum_empty,add_zero,full (hs 0) ho ht]
    | succ n ih =>
      rw [ih,hstep n,Finset.sum_range_succ,add_assoc,add_comm (b n)]
  simpa only [(C.zero (hs m).restrict).2,zero_add] using eq m

theorem filtration (ht : C.valid t) (P : ℕ → Submodule S N) (hs : ∀ n, Stable t (P n))
    (hstep : ∀ n, P (n+1) ≤ P n) (ho : P 0 = ⊤) (m : ℕ) (he : P m = ⊥) :
    C.value t = ∑ i ∈ Finset.range m, C.value ((hs i).between (hs (i+1))).modulo :=
  telescope ht P hs _ (fun n ↦ step ht (hs n) (hs (n+1)) (hstep n)) ho m he

theorem powers (ht : C.valid t) {J : Ideal S} (hs : Preserves t J) (m : ℕ)
    (he : power N J m = ⊥) :
    C.value t = ∑ i ∈ Finset.range m, C.value (hs.action i) := by
  refine telescope ht (power N J) hs.powers _ (fun n ↦ ?_) (power_zero _ _) m he
  let j := Submodule.inclusion (power_le N J n)
  let L := multiple (power N J n) J
  have hk : j.range = L.mkQ.ker := by
    rw [Submodule.ker_mkQ]
    ext x
    rw [show x ∈ L ↔ _ from multiple_mem N J n x]
    constructor
    · rintro ⟨y,rfl⟩
      exact y.prop
    intro h
    exact ⟨⟨x.val,h⟩,rfl⟩
  exact (C.short (v := (hs.powers (n+1)).restrict) (w := (hs.powers n).restrict)
    (t := hs.action n) j L.mkQ (Submodule.inclusion_injective (power_le N J n))
    L.mkQ_surjective hk (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (of_inclusion ht (hs.powers n))).2.2

end Associated

end BMSZ.Analysis.SectionTen.Moment
