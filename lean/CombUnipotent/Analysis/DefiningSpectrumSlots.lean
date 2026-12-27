import CombUnipotent.Analysis.OscillatorWeights

/-! # Grouping all nontrivial eigenvalues into pairs with multiplicity -/

noncomputable section
namespace BMSZ.Analysis.Weights

open Real

variable {n c : ℕ} {d : Fin n → ℝ}

/-- A compact indexing of all entries away from 1. -/
structure Slots (c : ℕ) (d : Fin n → ℝ) where
  size : ℕ
  t : Coord size
  pos : ∀ i, 0 < t i
  slot : Fin size × Fin c × Bool ↪ Fin n
  value : ∀ i j b, d (slot (i,j,b)) = exp (pm (t i) b)
  leftover : ∀ k, k ∉ Set.range slot → d k = 1

private theorem unique_pm {x y : ℝ} (hx : 1 < x) (hy : 1 < y) (b b' : Bool)
    (h : exp (pm (log x) b) = exp (pm (log y) b')) :
    x = y ∧ b = b' := by
  have hx' := log_pos hx
  have hy' := log_pos hy
  have he := exp_injective h
  have hl : log x = log y ∧ b = b' := by
    cases b <;> cases b' <;> simp [pm] at he ⊢ <;> linarith
  exact ⟨log_injOn_pos (lt_trans zero_lt_one hx) (lt_trans zero_lt_one hy) hl.1, hl.2⟩

theorem slots_of_pairs (hd : ∀ i, 0 < d i)
    (hpair : ∀ r : ℝ, r ≠ 0 →
      Fintype.card {i // d i = r} = Fintype.card {i // d i = r⁻¹})
    (hdiv : ∀ r : ℝ, c ∣ Fintype.card {i // d i = r}) :
    Nonempty (Slots c d) := by
  classical
  let v (i : Fin n) := max (d i) (d i)⁻¹
  let R := {r : Set.range v // 1 < r.val}
  let S (r : R) := Fin (Fintype.card {i // d i = r.val.val} / c)
  let J := Σ r : R, S r
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hcard (r : R) (b : Bool) : Fintype.card (S r × Fin c) =
      Fintype.card {i // d i = exp (pm (log r.val.val) b)} := by
    have hr := lt_trans zero_lt_one r.property
    simp only [S,Fintype.card_prod,Fintype.card_fin,Nat.div_mul_cancel (hdiv _)]
    cases b
    · simp only [pm,Bool.false_eq_true,ite_false,exp_neg,exp_log hr]
      exact hpair _ hr.ne'
    · simp only [pm,ite_true,exp_log hr]
  let E (r : R) (b : Bool) := Fintype.equivOfCardEq (hcard r b)
  let F : J × Fin c × Bool → Fin n := fun x ↦
    (E x.1.1 x.2.2 (x.1.2,x.2.1)).val
  have hinj : Function.Injective F := by
    rintro ⟨⟨r,u⟩,i,b⟩ ⟨⟨s,w⟩,j,b'⟩ h
    have he := congrArg d h
    change d (E r b (u,i)).val = d (E s b' (w,j)).val at he
    rw [(E r b (u,i)).property,(E s b' (w,j)).property] at he
    obtain ⟨hrs,rfl⟩ := unique_pm r.property s.property b b' he
    have hrs' : r = s := Subtype.ext (Subtype.ext hrs)
    subst s
    have h' : (u,i) = (w,j) := (E r b).injective (Subtype.ext h)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
    rfl
  let e' := Equiv.prodCongr e (Equiv.refl (Fin c × Bool))
  refine ⟨⟨_,fun i ↦ log (e i).1.val.val,fun i ↦ log_pos (e i).1.property,
    ⟨F ∘ e',hinj.comp e'.injective⟩,fun i j b ↦ (E (e i).1 b ((e i).2,j)).property,?_⟩⟩
  intro k hk
  by_contra hne
  have hv : 1 < v k := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact lt_of_lt_of_le ((one_lt_inv₀ (hd k)).mpr h) (le_max_right ..)
    · exact lt_of_lt_of_le h (le_max_left ..)
  let r : R := ⟨⟨v k,k,rfl⟩,hv⟩
  have hb : ∃ b, d k = exp (pm (log r.val.val) b) := by
    change ∃ b, d k = exp (pm (log (v k)) b)
    have hp := lt_trans zero_lt_one hv
    rcases max_choice (d k) (d k)⁻¹ with h|h
    · exact ⟨true, by change d k = exp (log (v k)); rw [exp_log hp]; exact h.symm⟩
    · change v k = (d k)⁻¹ at h
      exact ⟨false, by change d k = exp (-log (v k)); rw [exp_neg,exp_log hp,h,inv_inv]⟩
  obtain ⟨b,hb⟩ := hb
  obtain ⟨⟨u,j⟩,he⟩ := (E r b).surjective ⟨k,hb⟩
  apply hk
  refine ⟨e'.symm (⟨r,u⟩,j,b),?_⟩
  change F (e' (e'.symm _)) = k
  rw [e'.apply_symm_apply]
  exact congrArg Subtype.val he

theorem Slots.le_expanding (S : Slots c d) :
    S.size * c ≤ Fintype.card {i // 1 < d i} := by
  let f : Fin S.size × Fin c → {i // 1 < d i} := fun i ↦
    ⟨S.slot (i.1,i.2,true), by rw [S.value]; change 1 < exp (S.t i.1); exact one_lt_exp_iff.mpr (S.pos _)⟩
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have he : (i,j,true) = (k,l,true) := S.slot.injective (congrArg Subtype.val h)
    simpa using he
  simpa using Fintype.card_le_of_injective f hf

end BMSZ.Analysis.Weights
