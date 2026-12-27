import CombUnipotent.Analysis.IntegralCycleThickening

/-! # Additivity over short exact sequences without strictness of ideal powers -/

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

namespace Data

variable (d : Data.{u} S H B I)

theorem total_add (e : Seq (S := S) v w t) (hw : d.good w) {n : ℕ}
    (hm : power M I n = ⊥) : d.total n w = d.total n v + d.total n t := by
  induction n generalizing L M N with
  | zero => rw [total,total,total,add_zero]
  | succ n ih =>
    obtain ⟨hv,ht⟩ := d.short e hw
    have ha := d.stable hv
    have hp := d.stable hw
    have hz := d.stable ht
    have hu := e.pre_stable hp
    have hs := d.part hw hp
    have hs' := d.part hv ha
    let f := e.inside hp hz (e.image I)
    let g := e.outside hp hz (e.image I)
    let b := Seq.small ha hu (e.pre_le I)
    let c := Seq.large ha hu (e.pre_le I)
    have hn := next_power hm
    have hk := power_iff.mpr ((power_iff.mp hn).trans (annihilator_inj f.j f.inj))
    have hb := ih b (d.part hv hu).1 hk
    have hq := (reduction L I).trans (annihilator_inj c.j c.inj)
    have he := d.total_thin (d.short c hs'.2).1 hq
      (power_iff.mpr ((power_iff.mp hk).trans (annihilator_surj b.q b.onto)))
    rw [d.step hw,d.step hv,d.step ht,ih f hs.1 hn,hb,he,d.add g hs.2 (reduction M I),
      d.add c hs'.2 (reduction L I)]
    abel

theorem total_stable (hw : d.good w) {n : ℕ}
    (hm : power M I n = ⊥) : d.total (n+1) w = d.total n w := by
  induction n generalizing M with
  | zero =>
    have h : (⊤ : Submodule S M) = ⊥ := (power_zero M I).symm.trans hm
    have : Subsingleton M := ⟨fun x y ↦ (show x = 0 from h.le trivial).trans
      (show y = 0 from h.le trivial).symm⟩
    rw [d.total_empty,d.total_empty]
  | succ n ih =>
    rw [d.step hw,d.step hw,ih (d.part hw (d.stable hw)).1 (next_power hm)]

theorem total_compare (hw : d.good w) {r n : ℕ} (hr : power M I r = ⊥)
    (h : r ≤ n) : d.total n w = d.total r w := by
  induction h with
  | refl => rfl
  | step h ih =>
    rw [d.total_stable hw (power_iff.mpr ((Ideal.pow_le_pow_right h).trans (power_iff.mp hr))),ih]

def value (t : H → M →+ M) : B :=
  if h : d.good t then d.total (d.depth h).choose t else 0

theorem value_eq (hw : d.good w) {n : ℕ} (hm : power M I n = ⊥) :
    d.value w = d.total n w := by
  rw [value,dite_eq_left hw]
  rcases le_total (d.depth hw).choose n with h|h
  · exact (d.total_compare hw (d.depth hw).choose_spec h).symm
  exact d.total_compare hw hm h

variable [IsOrderedAddMonoid B]

def associated : Associated.{u} S H B where
  valid := d.good
  value := d.value
  zero w := ⟨d.zero w,by rw [value,dite_eq_left (d.zero w),d.total_empty]⟩
  positive h := by rw [value,dite_eq_left h]; exact d.total_pos h _
  short j q hi ho hq hl hr hw := by
    let e : Seq (S := S) _ _ _ := ⟨j,q,hi,ho,hq,hl,hr⟩
    have h := d.short e hw
    obtain ⟨n,hn⟩ := d.depth hw
    refine ⟨h.1,h.2,?_⟩
    rw [d.value_eq hw hn,d.value_eq h.1
      (power_iff.mpr ((power_iff.mp hn).trans (annihilator_inj j hi))),
      d.value_eq h.2 (power_iff.mpr ((power_iff.mp hn).trans (annihilator_surj q ho)))]
    exact d.total_add e hw hn

theorem thin (hw : d.good w) (h : I ≤ Module.annihilator S M) :
    d.associated.value w = d.read w := by
  obtain ⟨n,hn⟩ := d.depth hw
  exact (d.value_eq hw hn).trans (d.total_thin hw h hn)

end Data

end BMSZ.Analysis.SectionTen.Moment.Cycle
