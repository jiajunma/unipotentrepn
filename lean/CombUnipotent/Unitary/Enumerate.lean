import CombUnipotent.Unitary.Extension

/-! # Enumerate the sign choices at the cut and prove exactness -/

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Finset

variable {k : ℕ} {E F G : SYD} {a b c : Signs} {bs : DualPart}

/-- All two-part compositions of m inside a prescribed pair. -/
def parts (m : ℕ) (a : Signs) := splits .B m a

theorem mem_parts {m : ℕ} : b ∈ parts m a ↔ b.1+b.2 = m ∧ b ≤ a := by
  simp [parts,mem_splits,quaternionic]

theorem has_parts {m : ℕ} (h : m ≤ a.1 + a.2) : (parts m a).Nonempty :=
  splits_nonempty h (by simp [quaternionic])

def fresh (k : ℕ) (E : SYD) : Finset SYD :=
  let m := k - rows E
  (parts m (m,m)).image fun b ↦ (0,0) :: b :: E

def divide (k : ℕ) (a : Signs) (E : SYD) : Finset SYD :=
  (parts (rows (a :: E) - k) a).image fun b ↦ b :: (0,0) :: (a-b) :: E

def step (k : ℕ) : SYD → Finset SYD
  | [] => fresh k []
  | a :: E =>
    if rows (a :: E) ≤ k then fresh k (a :: E)
    else if rows E ≤ k then divide k a E
    else (step k E).image (a :: ·)

theorem step_new (h : rows E ≤ k) : step k E = fresh k E := by
  cases E with
  | nil => rfl
  | cons a E => rw [step,ite_eq_left h]

theorem step_nonempty (k : ℕ) (E : SYD) : (step k E).Nonempty := by
  induction E with
  | nil =>
    rw [step]
    exact (has_parts (a := (k,k)) (m := k) (by dsimp; omega)).image _
  | cons a E ih =>
    rw [step]
    split
    · unfold fresh
      exact (has_parts (by dsimp; omega)).image _
    split
    · unfold divide
      exact (has_parts (by rw [rows]; omega)).image _
    exact ih.image _

theorem Extends.mem (t : Extends k E F) : F ∈ step k E := by
  induction t with
  | new E a h =>
    rw [step_new (by omega)]
    exact mem_image.mpr ⟨a,mem_parts.mpr ⟨by omega,by constructor <;> dsimp <;> omega⟩,rfl⟩
  | split E b c hs h =>
    have hr : rows ((b+c) :: E) = b.1+b.2+k := by
      simp only [rows,Prod.fst_add,Prod.snd_add]
      omega
    rw [step,ite_eq_right (by omega),ite_eq_left (by omega)]
    refine mem_image.mpr ⟨b,mem_parts.mpr ⟨by omega,
      ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩⟩,?_⟩
    rw [show b+c-b = c from Prod.ext (Nat.add_sub_cancel_left _ _) (Nat.add_sub_cancel_left _ _)]
  | strip a h _ ih =>
    rw [step,ite_eq_right (by rw [rows]; omega),ite_eq_right (not_le.mpr h)]
    exact mem_image_of_mem _ ih

theorem of_fresh (hr : rows E ≤ k) (h : F ∈ fresh k E) : Extends k E F := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  have := (mem_parts.mp ha).1
  exact .new E a (by omega)

theorem of_divide (hk : k < rows (a :: E)) (h : F ∈ divide k a E) :
    Extends k (a :: E) F := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h
  obtain ⟨he,hc⟩ := mem_parts.mp hb
  have h₁ := hc.1
  have h₂ := hc.2
  rw [rows] at he hk
  have ht := Extends.split (k := k) E b (a-b) (by omega)
    (by simp only [Prod.fst_sub,Prod.snd_sub]; omega)
  rwa [show b + (a-b) = a from Prod.ext (Nat.add_sub_of_le h₁) (Nat.add_sub_of_le h₂)] at ht

theorem mem_step : F ∈ step k E ↔ Extends k E F := by
  refine ⟨?_,Extends.mem⟩
  induction E generalizing F with
  | nil => exact of_fresh (Nat.zero_le k)
  | cons a E ih =>
    rw [step]
    split
    · next h => exact of_fresh h
    · next h =>
      split
      · exact of_divide (lt_of_not_ge h)
      · next hr =>
        intro ht
        obtain ⟨G,hG,rfl⟩ := mem_image.mp ht
        exact .strip a (lt_of_not_ge hr) (ih hG)

end BMSZ.TypeA.Induction
