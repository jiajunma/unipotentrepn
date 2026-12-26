import CombUnipotent.Cell.Swap
import CombUnipotent.Specht.RestrictedTests

/-! # Direct stabilizer multiplicities after the even sign condition -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

open SignedPerm Paired Roots Sum

open Representation

variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- Removing the odd coset from a stabilizer adds the parity twist
when (and only when) the odd coset is present. -/
theorem even_subgroup (S : Subgroup (SignedPerm I)) (h : ∃ g ∈ S, parity g = -1)
    (ρ : Representation ℂ (SignedPerm I) V) :
    inducedMultiplicity (even I ⊓ S).subtype 1 ρ =
    inducedMultiplicity S.subtype 1 ρ + inducedMultiplicity S.subtype 1 (twist parity ρ) := by
  let T := (even I).comap S.subtype
  let ι := S.subtype.comp T.subtype
  have he : inducedMultiplicity (even I ⊓ S).subtype 1 ρ =
      inducedMultiplicity ι 1 ρ := by
    apply trivial_range
    intro g
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨⟨⟨g.val,g.prop.2⟩,g.prop.1⟩,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨⟨g.val.val,g.prop,g.val.prop⟩,rfl⟩
  obtain ⟨a,ha,hv⟩ := h
  have hc : Cut T (parity.comp S.subtype) :=
    ⟨fun k ↦ parity_sq k.val,fun _ ↦ mem_even,⟨⟨a,ha⟩,hv⟩⟩
  let := Fintype.ofFinite S
  let := Fintype.ofFinite T
  rw [he]
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_add,mult_avg,mult_avg,mult_avg]
  simp only [MonoidHom.one_apply,mul_one,char_twist]
  exact hc.averages (fun k ↦ ρ.character k.val)

theorem no_odd_subgroup (S : Subgroup (SignedPerm I)) (h : ¬∃ g ∈ S, parity g = -1) :
    even I ⊓ S = S := by
  apply inf_eq_right.mpr
  intro g hg
  exact mem_even.mpr ((mul_self_eq_one_iff.mp (parity_sq g)).resolve_right
    (fun he ↦ h ⟨g,hg,he⟩))

namespace Component

def subgroup (c : Component) : Subgroup (SignedPerm c.I) :=
  if c.b.full then stabilizer c.x else even c.I ⊓ stabilizer c.x

def bothOrders (c : Component) : Prop := c.b.full = false ∧ 0 < c.b.k

theorem subgroup_iff (c : Component) (ρ : Representation ℂ (SignedPerm c.I) V) :
    inducedMultiplicity c.subgroup.subtype 1 ρ =
      inducedMultiplicity c.S.incl c.S.χ ρ +
      if c.bothOrders then inducedMultiplicity c.S.incl c.S.χ (twist parity ρ) else 0 := by
  have he (σ : Representation ℂ (SignedPerm c.I) V) :
      inducedMultiplicity c.S.incl c.S.χ σ =
      inducedMultiplicity (stabilizer c.x).subtype 1 σ :=
    stab_mult c.b _ _ _ _
  rw [he,he]
  by_cases hf : c.b.full = true
  · rw [subgroup,ite_eq_left hf,ite_eq_right (show ¬c.bothOrders by simp [bothOrders,hf]),add_zero]
  rw [subgroup,ite_eq_right hf]
  by_cases hk : 0 < c.b.k
  · have ho : c.bothOrders := ⟨by simpa using hf,hk⟩
    rw [ite_eq_left ho]
    exact even_subgroup _ (c.odd_stab.mpr hk) _
  · rw [no_odd_subgroup _ (mt c.odd_stab.mp hk),
      ite_eq_right (show ¬c.bothOrders from fun he ↦ hk he.2),add_zero]

open Analysis (Kind)

theorem bad_subgroup (xs : DualPart) (s : Kind) :
    (Bpart xs s).subgroup = weightStab (badType (.classical s)) (Bpart xs s).x := by
  rw [subgroup,show (Bpart xs s).b.full = Bad.odd s from rfl,weightStab]
  cases s <;> first | rfl | exact (top_inf_eq (stabilizer _)).symm

theorem good_subgroup (xs : DualPart) (s : Kind) :
    (Gpart xs s).subgroup = weightStab (goodIntegral (.classical s)) (Gpart xs s).x := by
  rw [subgroup,show (Gpart xs s).b.full = fullGroup (root s) from rfl,weightStab]
  cases s <;> first | rfl | exact (top_inf_eq (stabilizer _)).symm

end Component

end

end BMSZ.Counting.Symbols
