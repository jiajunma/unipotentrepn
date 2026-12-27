import CombUnipotent.Theory.ReductionSheets

/-! # Detect simplicity by restriction of nonnegative character multiplicities -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace PacketWeight
variable {U S H V R : Type}

def atom (x : U) : U →₀ ℕ := Finsupp.single x 1

theorem atom_injective : Function.Injective (atom (U := U)) := by
  intro a b he
  by_contra hn
  have h := DFunLike.congr_fun he a
  simp [atom,Ne.symm hn] at h

/-- Multiplicity after restriction from a full group of index two. -/
def restrict (c : Clifford U S) (w : U →₀ ℕ) (y : S) : ℕ :=
  w.sum (fun x n ↦ if c.lies x y then n else 0)

variable {c : Clifford U S} {w : U →₀ ℕ} {v : S}

theorem positive {x : U} (hx : x ∈ w.support) {y : S} (hy : c.lies x y) :
    0 < restrict c w y := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (s := w.support) (f := fun z ↦ if c.lies z y then w z else 0) (fun _ _ ↦ Nat.zero_le _) hx)
  rw [ite_eq_left hy]
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)

theorem over (h : ∀ y, restrict c w y = if y = v then 1 else 0)
    {x : U} (hx : x ∈ w.support) : c.lies x v := by
  obtain ⟨y,hy⟩ := c.below x
  have hp := positive hx hy
  rw [h] at hp
  split at hp
  · next he => exact he ▸ hy
  · contradiction

/-- The sole connected constituent occurs once. Positivity alone
then forces a single irreducible on the full group. -/
theorem one_of_restriction (h : ∀ y, restrict c w y = if y = v then 1 else 0) :
    ∃ x, w = atom x ∧ c.lies x v := by
  have he : w.sum (fun _ n ↦ n) = 1 := by
    calc
      _ = restrict c w v := Finset.sum_congr rfl (fun _ hz ↦ (ite_eq_left (over h hz)).symm)
      _ = 1 := by rw [h,ite_eq_left rfl]
  obtain ⟨x,hx⟩ := (Finsupp.sum_eq_one_iff w).mp he
  exact ⟨x,hx,over h (by simp [hx])⟩

def push (d : U → U) (w : U →₀ ℕ) : U →₀ ℕ := Finsupp.mapDomain d w

theorem push_atom (d : U → U) (x : U) : push d (atom x) = atom (d x) := by
  simp [push,atom]

/-- This records restriction and twisting on characters before
simplicity of the induced module has been deduced. -/
structure Compatibility (c : Clifford U S) (g : Clifford V R)
    (lower : H × R → S) (w : H × V → U →₀ ℕ) : Prop where
  restriction : ∀ a x t, restrict c (w (a,x)) t =
    Nat.card {y // g.lies x y ∧ t = lower (a,y)}
  twist : ∀ a x, w (a,g.det x) = push c.det (w (a,x))

namespace Compatibility
variable {g : Clifford V R} {lower : H × R → S} {p : H × V → U →₀ ℕ}
  (d : Compatibility c g lower p) (hf : ∀ x, g.det x ≠ x)
include d hf

theorem component (a : H) {x : V} {y : R} (hy : g.lies x y) :
    ∃ u, p (a,x) = atom u ∧ c.lies u (lower (a,y)) := by
  apply one_of_restriction
  intro t
  rw [d.restriction]
  have hn {z} (hz : g.lies x z) := g.unique_below hf hz hy
  split
  · rename_i he
    let : Unique {z // g.lies x z ∧ t = lower (a,z)} :=
      ⟨⟨⟨y,hy,he⟩⟩,fun v ↦ Subtype.ext (hn v.property.1)⟩
    exact Nat.card_unique
  · rename_i he
    have : IsEmpty {z // g.lies x z ∧ t = lower (a,z)} :=
      ⟨fun v ↦ he (v.property.2.trans (congrArg (fun z ↦ lower (a,z)) (hn v.property.1)))⟩
    simp

theorem lift :
    ∃ f : H × V → U, (∀ a, p a = atom (f a)) ∧ Clifford.Square c g lower f := by
  have hu (a : H × V) : ∃ u, p a = atom u := by
    obtain ⟨y,hy⟩ := g.below a.2
    obtain ⟨u,h,_⟩ := d.component hf a.1 hy
    exact ⟨u,h⟩
  choose f e using hu
  refine ⟨f,e,?_,?_⟩
  · intro a x y hy
    obtain ⟨u,h,hu⟩ := d.component hf a hy
    exact (atom_injective (h.symm.trans (e _))) ▸ hu
  · intro a x
    apply atom_injective
    rw [← e,d.twist,e,push_atom]

end Compatibility


/-- Restriction to the first orientation is already faithful on
multiplicities in the very even orthogonal case. -/
theorem read_first (d : c.Oriented) (p : U →₀ ℕ) (y : {t // d.first t}) :
    restrict c p y.val = p (d.packetEquiv y) := by
  have hy : c.lies (d.packetEquiv y) y.val := c.lies_lift y.val
  change ∑ x ∈ p.support, (if c.lies x y.val then p x else 0) = _
  rw [Finset.sum_eq_single (d.packetEquiv y),ite_eq_left hy]
  · intro u _ hu
    exact ite_eq_right (fun hx ↦ hu (d.unique_above hx hy))
  · intro h
    rw [ite_eq_left hy]
    exact Finsupp.notMem_support_iff.mp h

theorem oriented (d : c.Oriented) (y : {t // d.first t})
    (h : ∀ z : {t // d.first t}, restrict c w z.val = if z = y then 1 else 0) :
    w = atom (d.packetEquiv y) := by
  ext x
  obtain ⟨z,rfl⟩ := d.packetEquiv.surjective x
  rw [← read_first,h,atom,Finsupp.single_apply,d.packetEquiv.injective.eq_iff]
  simp [eq_comm]

end PacketWeight

end BMSZ.Theory
