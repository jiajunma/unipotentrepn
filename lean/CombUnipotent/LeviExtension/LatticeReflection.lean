import CombUnipotent.LeviExtension.LatticeLayers

/-! # Recovering a comparable pair of submodules by successive cancellation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

namespace ParameterLattice

variable (L : ParameterLattice M) {T U : L.fibre.Parts}

/-- One measurement in the smaller fibre allows subtraction of a
representative in the smaller submodule at the cost of one power. -/
theorem subtract_layer {n : ℕ} (h : L.layer n U ≤ L.layer n T)
    (x : X) (hx : L.z.range.mkQ x ∈ U.val) (ha : (L.z ^ n) x ∈ L.A) :
    ∃ y, L.z.range.mkQ y ∈ T.val ∧ ∃ c : L.A, (L.z ^ n) (x - y) = L.z c.val := by
  let a : L.A := ⟨_,ha⟩
  have hw : L.restricted.range.mkQ a ∈ (L.layer n U).val :=
    (L.mem_layer n U _).mpr ⟨a,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨b,⟨y,hy,he⟩,hb⟩ := (L.mem_layer n T _).mp (h hw)
  have e : L.restricted.range.mkQ (a - b) = 0 := by rw [map_sub,hb,sub_self]
  obtain ⟨c,hc⟩ := (L.in_auxiliary_kernel _).mp e
  refine ⟨y,hy,c,?_⟩
  rw [map_sub,he]
  exact hc.symm

theorem detect_at_power (le : T ≤ U) (n : ℕ)
    (h : ∀ k ≤ n, L.layer k U ≤ L.layer k T) (x : X)
    (hx : L.z.range.mkQ x ∈ U.val) (ha : (L.z ^ n) x ∈ L.A) :
    L.z.range.mkQ x ∈ T.val := by
  induction n generalizing x with
  | zero =>
    obtain ⟨y,hy,c,hc⟩ := L.subtract_layer (h _ le_rfl) x hx ha
    have e : L.z.range.mkQ (x - y) = 0 := by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact ⟨c.val,hc.symm⟩
    rw [map_sub,sub_eq_zero] at e
    exact e.symm ▸ hy
  | succ n ih =>
    obtain ⟨y,hy,c,hc⟩ := L.subtract_layer (h _ le_rfl) x hx ha
    rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply] at hc
    have hz : (L.z ^ n) (x - y) ∈ L.A := (L.regular hc).symm ▸ c.prop
    have hd : L.z.range.mkQ (x - y) ∈ U.val := by
      rw [map_sub]
      exact U.val.sub_mem hx (le hy)
    have t := ih (fun k hk ↦ h k (Nat.le_succ_of_le hk)) _ hd hz
    rw [map_sub] at t
    exact (T.val.sub_mem_iff_left hy).mp t

theorem reflect_layers {n : ℕ} (ha : ∀ x, (L.z ^ n) x ∈ L.A)
    (le : T ≤ U) (h : ∀ k : Fin (n+1), L.layer k.val T = L.layer k.val U) : T = U := by
  apply le_antisymm le
  intro v hv
  obtain ⟨x,rfl⟩ := L.z.range.mkQ_surjective v
  exact L.detect_at_power le n (fun k hk ↦ (h ⟨k,Nat.lt_succ_of_le hk⟩).ge) x hv (ha x)

end ParameterLattice
end BMSZ.Theory.LeviExtension
