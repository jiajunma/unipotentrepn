import CombUnipotent.Analysis.IntegralCycleCharacter

/-! # The determinant character on the commuting row tests -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

universe u
variable {G K V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart}
  {L M N : Type u}
  [AddCommGroup L] [Module (Poly V) L]
  [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {v : K → L →+ L} {w : K → M →+ M} {t : K → N →+ N}
  {u₀ : G → L →+ L} {u₁ : G → M →+ M} {u₂ : G → N →+ N}
  {ρ : K → G} {I : Ideal (Poly V)}
open BMSZ.Orbit.MYD _root_.ILS
variable {x : Module.End ℂ V} {η : G →* ℂ} {E F : ILS}
  (T : RowTests s x)

open Characters

def parity (p q : ℕ) (i : ℕ × ℂ) :=
  if i.2 = 1 then exponent p q i.1 else exponent q p i.1

def alter (r : ℕ) (b : Bool) := if Even r then b else !b

theorem alter_twice (r : ℕ) (b : Bool) : alter r (alter r b) = b := by
  simp only [alter]
  split <;> simp

theorem alter_entry (r : ℕ) (b : Bool) (z : ℤ) :
    entry (alter r b) z = (-1:ℤ)^r * entry b z := by
  rw [neg_one_pow_eq_ite]
  by_cases h : Even r <;> cases b <;> simp [alter,h,entry]

theorem alter_bit (r : ℕ) (b : Bool) :
    bit (alter r b) = (-1:ℂ)^r * bit b := by
  rw [neg_one_pow_eq_ite]
  by_cases h : Even r <;> simp [alter,h,bit_neg]

def shift (p q : ℕ) : (T.rows → Bool) ≃ (T.rows → Bool) where
  toFun ε i := alter (parity p q i) (ε i)
  invFun ε i := alter (parity p q i) (ε i)
  left_inv _ := funext (fun _ ↦ alter_twice _ _)
  right_inv _ := funext (fun _ ↦ alter_twice _ _)

theorem on_test (hx : x ∈ C.p) (hn : IsNilpotent x) (i : T.rows) (p q : ℕ) :
    character s p q (T.lift i) = (-1:ℂ) ^ parity p q i := by
  obtain ⟨l,hl⟩ := hn
  have hi := (T.active _).mp i.prop
  have hr : i.val.1 < l := by
    by_contra! h
    exact (Nat.ne_of_gt hi.2.2.2) (Graded.vacant (pow_eq_zero_of_le h hl) i.val.2)
  change factor C (s.rep (T.lift i)) p q = _
  rw [factor_product (T.probe i).toCentral hx hl,Finset.prod_eq_single i.val.1]
  · rw [(T.probe i).test,(T.probe i).test]
    rcases hi.2.2.1 with h|h <;> simp [h,parity,show (1:ℂ) ≠ -1 by norm_num,
      show (-1:ℂ) ≠ 1 by norm_num]
  · intro j _ hj; simp [(T.probe i).test,hj]
  exact fun h ↦ False.elim (h (Finset.mem_range.mpr hr))

omit [FiniteDimensional ℂ V] in
theorem diagram_shift (hd : C.d = 1) (he : C.ε = 1) (hf : Fits C x E)
    (p q : ℕ) (ε : T.rows → Bool) :
    (diagram T E (shift T p q ε)).marked =
      ((diagram T E ε).twistBD ((-1)^p) ((-1)^q)).marked := by
  apply marked_eq.mpr
  intro n
  apply (cell_eq n).mpr
  intro a ha
  rw [diagram_cell T E _ n ha]
  by_cases h : 1 = (-1:ℂ)^n
  · rw [cell_formula _ _ _ _ _ h,Characters.weight,diagram_cell T E _ n ha]
    by_cases hz : cell E n a = 0
    · simp [hz,entry]
    have hi : (n,a) ∈ T.rows := (T.active _).mpr
      ⟨hd.trans h,he.trans h,ha,by rw [← hf n a ha];omega⟩
    have hn : entry (ε ⟨(n,a),hi⟩) (cell E n a) ≠ 0 := by
      intro e
      have := entry_abs (ε ⟨(n,a),hi⟩) (cell E n a)
      rw [e] at this
      omega
    rw [flag,flag,dite_eq_left hi,dite_eq_left hi,ite_eq_right hn]
    exact alter_entry _ _ _
  have hm : (n+1)%2 = 0 := by
    simp only [neg_one_pow_eq_ite,Nat.even_iff] at h
    split at h <;> first | contradiction | omega
  have hi : (n,a) ∉ T.rows := fun hu ↦ h (hd.symm.trans ((T.active _).mp hu).1)
  have ht : cell ((diagram T E ε).twistBD ((-1)^p) ((-1)^q)) n a =
      cell (diagram T E ε) n a := by simp [cell,marked_twist,twistBDRow,hm]
  rw [ht,diagram_cell T E _ n ha,flag,flag,dite_eq_right hi,dite_eq_right hi]

end BMSZ.Analysis.SectionTen.Moment.Cycle
