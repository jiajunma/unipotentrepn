import CombUnipotent.Howe.WeylSupport
import CombUnipotent.Annihilator.ReflectedPartitions

/-! # A simple reflection reverses just one factor of the character denominator -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

namespace Flag.Roots
variable (R : B.Roots)

theorem difference_perm {l k : List R.positive} (h : l.Perm k) (p : B.Weight → ℂ)
    (μ : B.Weight) : R.difference l p μ = R.difference k p μ := by
  induction h generalizing μ with
  | nil => rfl
  | cons a _ ih => rw [R.difference_step,R.difference_step,ih,ih]
  | swap a b l =>
    simp only [difference_step]
    rw [add_right_comm μ b.val a.val]
    ring
  | trans _ _ ih jk => exact (ih _).trans (jk _)

theorem off_perm (a : R.simples) :
    let l := (Finset.univ : Finset R.positive).toList.erase a.val
    (l.map (R.offSimple a)).Perm l := by
  let L := (Finset.univ : Finset R.positive).toList
  have hn : L.Nodup := Finset.nodup_toList _
  have e : ∀ b, b ∈ L.erase a.val ↔ b ≠ a.val := by
    intro b
    rw [hn.mem_erase_iff]
    simp [L]
  have hi := (R.off_involutive a).injective
  apply (List.perm_ext_iff_of_nodup ((hn.erase a.val).map hi) (hn.erase a.val)).mpr
  intro b
  rw [List.mem_map,e]
  constructor
  · rintro ⟨c,hc,rfl⟩ he
    exact (e c).mp hc (hi (he.trans (R.off_self a).symm))
  intro h
  refine ⟨R.offSimple a b,(e _).mpr fun he ↦ h ?_,R.off_involutive a b⟩
  exact hi (he.trans (R.off_self a).symm)

variable (a : R.simples) (p : B.Weight → ℂ)
  (hp : ∀ μ, p (R.reflect a.val μ + a.val.val) = p μ)
include hp

theorem difference_off (l : List R.positive) (hl : a.val ∉ l) (μ : B.Weight) :
    R.difference l p (R.reflect a.val μ + a.val.val) =
      R.difference (l.map (R.offSimple a)) p μ := by
  induction l generalizing μ with
  | nil => exact hp μ
  | cons b l ih =>
    have hb : b ≠ a.val := fun h ↦ hl (by rw [h]; simp)
    have hn : a.val ∉ l := fun h ↦ hl (List.mem_cons_of_mem _ h)
    have e : R.reflect a.val μ + a.val.val + b.val =
        R.reflect a.val (μ + (R.offSimple a b).val) + a.val.val := by
      rw [map_add,R.off_value a b hb,add_right_comm]
      exact congrArg (fun v ↦ R.reflect a.val μ + v + a.val.val)
        ((R.reflect a.val).symm_apply_apply b.val).symm
    rw [List.map_cons,R.difference_step,R.difference_step,e,ih hn,ih hn]

theorem denominator_reflect (μ : B.Weight) :
    R.denominator p (R.reflect a.val μ) = -R.denominator p μ := by
  let L := (Finset.univ : Finset R.positive).toList
  let l := L.erase a.val
  have ht : L.Perm (a.val :: l) := List.perm_cons_erase (by simp [L])
  have hd (z) : R.difference l p (R.reflect a.val z + a.val.val) = R.difference l p z :=
    (R.difference_off a p hp l (Finset.nodup_toList _).not_mem_erase z).trans
      (R.difference_perm (R.off_perm a) p z)
  have he := hd (μ+a.val.val)
  rw [map_add,R.reflect_self,neg_add_cancel_right] at he
  change R.difference L p _ = -R.difference L p _
  rw [R.difference_perm ht,R.difference_perm ht,R.difference_step,R.difference_step,hd,he,neg_sub]

end Flag.Roots

end BMSZ.Counting.Continuation.AV
