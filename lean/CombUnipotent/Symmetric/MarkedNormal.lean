import CombUnipotent.Symmetric.MarkedProfile
import CombUnipotent.Symmetric.MarkedStabilizer

/-! # The standard representative and the orbit set of the marked involutions -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv Sum Paired
open scoped Classical

variable {n m z : ℕ} (x : Marked n) (p : Profile n)

def standard : Marked n :=
  ((paired (Matching.standard (Matching.letters p.t))).append false p.first).append true p.second

theorem realizes_standard (u : Bool) : (standard p).Realizes u (p.inducer u) := by
  unfold standard Profile.inducer
  apply Realizes.append
  · apply Realizes.append
    · exact paired_realizes u _
    · intro i hi
      exact False.elim ((Matching.standard (Matching.letters p.t)).prop.2 i hi)
  · intro i _
    obtain ⟨i|j, rfl⟩ := p.first.surjective i <;> simp [paired]

variable (b : Bool) (e : Fin n ⊕ Fin z ≃ Fin m)

def newSingles (h : ∀ i, x.partner i = i → x.plus i ≠ b) :
    Fin z ≃ (x.append b e).Solo b :=
  Equiv.ofBijective (fun j ↦ ⟨e (inr j), by simp⟩) (by
    refine ⟨fun _ _ he ↦ inr.inj (e.injective (congrArg Subtype.val he)), ?_⟩
    rintro ⟨k, hk⟩
    obtain ⟨i|j, rfl⟩ := e.surjective k
    · exact False.elim (by simpa using (x.append_color b e h _).mpr hk)
    · exact ⟨j, rfl⟩)

def oldSingles : x.Solo (!b) ≃ (x.append b e).Solo (!b) :=
  Equiv.ofBijective (fun i ↦ ⟨e (inl i.val), by simp [i.prop.1, i.prop.2]⟩) (by
    refine ⟨fun _ _ he ↦ Subtype.ext (inl.inj (e.injective (congrArg Subtype.val he))), ?_⟩
    rintro ⟨k, hk⟩
    obtain ⟨i|j, rfl⟩ := e.surjective k
    · exact ⟨⟨i, by simpa using hk⟩, rfl⟩
    · cases b <;> simp at hk)

@[simp] theorem profile_standard : (standard p).profile = p := by
  let m := Matching.standard (Matching.letters p.t)
  have hf : ∀ i, (paired m).partner i = i → (paired m).plus i ≠ false :=
    fun i hi ↦ False.elim (m.prop.2 i hi)
  have ht : ∀ i, ((paired m).append false p.first).partner i = i →
      ((paired m).append false p.first).plus i ≠ true := by
    intro i _
    obtain ⟨i|j, rfl⟩ := p.first.surjective i <;> simp [paired]
  apply profile_eq
  · exact (Fintype.card_congr ((newSingles _ _ p.first hf).trans
      (oldSingles _ true p.second))).symm.trans (Fintype.card_fin _)
  · exact (Fintype.card_congr (newSingles _ _ p.second ht)).symm.trans (Fintype.card_fin _)

abbrev Slots (p : Profile n) := Parts (Fin p.t) (Fin p.c) (Fin p.d)

def order : Slots p ≃ Fin n :=
  (Equiv.sumCongr ((Equiv.sumCongr (Matching.letters p.t) (Equiv.refl _)).trans p.first)
    (Equiv.refl _)).trans p.second

theorem partner_order (a : Slots p) :
    (standard p).partner (order p a) = order p (other a) := by
  rcases a with ((⟨i, t⟩|j)|k)
  · simp [standard, order, other, paired, Matching.standard_apply]
  · simp [standard, order, other]
  · simp [standard, order, other]

theorem plus_order (a : Slots p) : (standard p).plus (order p a) = a.isRight := by
  rcases a with ((i|j)|k) <;> simp [standard, order, paired]

def number : Slots x.profile ≃ Parts x.Start (x.Solo false) (x.Solo true) :=
  Equiv.sumCongr (Equiv.sumCongr ((Fintype.equivFin x.Start).symm.prodCongr (Equiv.refl _))
    (Fintype.equivFin (x.Solo false)).symm) (Fintype.equivFinOfCardEq x.profile_d.symm).symm

theorem number_other (a : Slots x.profile) : x.number (other a) = other (x.number a) := by
  rcases a with ((⟨i, t⟩|j)|k) <;> rfl

theorem number_color (a : Slots x.profile) : (x.number a).isRight = a.isRight := by
  cases a <;> rfl

def normalizer : S n := (order x.profile).symm.trans (x.number.trans x.letters)

theorem normalize : x.normalizer • standard x.profile = x := by
  rw [move_iff]
  have h (a : Slots x.profile) : x.normalizer (order x.profile a) = x.letters (x.number a) :=
    congrArg (x.number.trans x.letters) ((order x.profile).symm_apply_apply a)
  constructor <;> intro i <;> obtain ⟨a, rfl⟩ := (order x.profile).surjective i
  · rw [h, partner_read, partner_order, h, number_other]
  · rw [h, plus_read, plus_order, number_color]

theorem orbit_iff (y : Marked n) : y ∈ MulAction.orbit (S n) x ↔ y.profile = x.profile := by
  constructor
  · rintro ⟨g, rfl⟩
    exact x.profile_move g
  · intro h
    refine MulAction.mem_orbit_iff.mpr ⟨y.normalizer * x.normalizer⁻¹, ?_⟩
    rw [mul_smul, inv_smul_eq_iff.mpr x.normalize.symm, ← h, normalize]

end BMSZ.Counting.Symmetric.Marked
