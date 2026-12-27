import CombUnipotent.Analysis.IntegralCycleComparison

/-! # A valuation extended from the orbit ideal to its finite thickenings -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap
open scoped Classical

universe u
variable {S H B : Type*} [CommRing S] [AddCommGroup B] [PartialOrder B]
  {L M N : Type u} [AddCommGroup L] [Module S L] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N]
  {I : Ideal S} {v : H → L →+ L} {w : H → M →+ M} {t : H → N →+ N}
  {U A : Submodule S L} {P : Submodule S M} {T : Submodule S N}

/-- Only modules killed by the ideal require a point-fibre value.
The ambient domain is closed under equivariant subquotients. -/
structure Data (S H B : Type*) [CommRing S] [AddCommGroup B] [PartialOrder B] (I : Ideal S) where
  good : ∀ {M : Type u} [AddCommGroup M] [Module S M], (H → M →+ M) → Prop
  zero : ∀ {M : Type u} [AddCommGroup M] [Module S M] [Subsingleton M] (w : H → M →+ M), good w
  depth : ∀ {M : Type u} [AddCommGroup M] [Module S M] {w : H → M →+ M},
    good w → ∃ n, power M I n = ⊥
  stable : ∀ {M : Type u} [AddCommGroup M] [Module S M] {w : H → M →+ M},
    good w → Stable w (multiple M I)
  short : ∀ {L M N : Type u} [AddCommGroup L] [Module S L] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] {v : H → L →+ L} {w : H → M →+ M} {t : H → N →+ N},
    Seq (S := S) v w t → good w → good v ∧ good t
  read : ∀ {M : Type u} [AddCommGroup M] [Module S M], (H → M →+ M) → B
  empty : ∀ {M : Type u} [AddCommGroup M] [Module S M] [Subsingleton M] (w : H → M →+ M),
    read w = 0
  pos : ∀ {M : Type u} [AddCommGroup M] [Module S M] {w : H → M →+ M},
    good w → I ≤ Module.annihilator S M → 0 ≤ read w
  add : ∀ {L M N : Type u} [AddCommGroup L] [Module S L] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] {v : H → L →+ L} {w : H → M →+ M} {t : H → N →+ N},
    Seq (S := S) v w t → good w → I ≤ Module.annihilator S M → read w = read v + read t

namespace Data

variable (d : Data.{u} S H B I)

def total : ℕ → ∀ {M : Type u} [AddCommGroup M] [Module S M], (H → M →+ M) → B
  | 0, _, _, _, _ => 0
  | n+1, _, _, _, w =>
    if h : d.good w then
      d.read (d.stable h).modulo + total n (d.stable h).restrict
    else 0

theorem step (hw : d.good w) (n : ℕ) :
    d.total (n+1) w = d.read (d.stable hw).modulo + d.total n (d.stable hw).restrict := by
  rw [total,dite_eq_left hw]

theorem part (hw : d.good w) (hs : Stable w P) :
    d.good hs.restrict ∧ d.good hs.modulo := d.short (Seq.sub hs) hw

theorem total_empty (n : ℕ) [Subsingleton M] (w : H → M →+ M) : d.total n w = 0 := by
  induction n generalizing M with
  | zero => rw [total]
  | succ n ih => rw [d.step (d.zero w),d.empty,ih,add_zero]

theorem total_thin (hw : d.good w) (hi : I ≤ Module.annihilator S M)
    {n : ℕ} (hm : power M I n = ⊥) : d.total n w = d.read w := by
  cases n with
  | zero =>
    have h : (⊤ : Submodule S M) = ⊥ := (power_zero M I).symm.trans hm
    have : Subsingleton M := ⟨fun x y ↦ (show x = 0 from h.le trivial).trans
      (show y = 0 from h.le trivial).symm⟩
    rw [total,d.empty]
  | succ n =>
    have h := multiple_iff.mpr hi
    have : Subsingleton (multiple M I) := by rw [h]; infer_instance
    rw [d.step hw,d.total_empty,add_zero,d.add (Seq.sub (d.stable hw)) hw hi,d.empty (d.stable hw).restrict,zero_add]

theorem total_pos [IsOrderedAddMonoid B] (hw : d.good w) (n : ℕ) : 0 ≤ d.total n w := by
  induction n generalizing M with
  | zero => rw [total]
  | succ n ih =>
    rw [d.step hw]
    have h := d.part hw (d.stable hw)
    exact add_nonneg (d.pos h.2 (reduction _ _)) (ih h.1)

end Data

end BMSZ.Analysis.SectionTen.Moment.Cycle
