import CombUnipotent.Unitary.TowerDefect

/-! # Two projectors and the graded ranks of an odd complex matrix -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

/-- Complementary projectors for the complexified maximal compact.
The value true labels the positive summand. -/
structure Sides (V : Type*) [AddCommGroup V] [Module ℂ V] where
  p : Bool → Module.End ℂ V
  same : ∀ b x, p b (p b x) = p b x
  other : ∀ b x, p (!b) (p b x) = 0
  sum : ∀ x, p true x + p false x = x

variable {C : Sides V} {D : Sides W}

def Reverses (C : Sides V) (T : Module.End ℂ V) : Prop :=
  ∀ b x, C.p (!b) (T x) = T (C.p b x)

def move (i : ℕ) (b : Bool) := if i%2 = 0 then b else !b

theorem move_succ (i : ℕ) (b : Bool) : move (i+1) b = !move i b := by
  unfold move
  split_ifs <;> first | rfl | omega | simp

theorem move_flip (i : ℕ) (b : Bool) : move i (!b) = !move i b := by
  unfold move
  split <;> rfl

theorem move_twice (i : ℕ) (b : Bool) : move i (move i b) = b := by
  unfold move
  split <;> simp

theorem Reverses.powers (h : Reverses C T) (i : ℕ) (b : Bool) (x : V) :
    C.p (move i b) ((T^i) x) = (T^i) (C.p b x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [move_succ,pow_succ',Module.End.mul_eq_comp,comp_apply,comp_apply,h,ih]

def image (C : Sides V) (T : Module.End ℂ V) (i : ℕ) (b : Bool) :=
  range ((T^i).comp (C.p b))

theorem Reverses.image_eq (h : Reverses C T) (i : ℕ) (b : Bool) :
    image C T i b = range (T^i) ⊓ range (C.p (move i b)) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨_,rfl⟩,⟨(T^i) y,h.powers i b y⟩⟩
  · rintro ⟨⟨y,rfl⟩,⟨z,hz⟩⟩
    refine ⟨y,?_⟩
    rw [comp_apply,← h.powers,← hz,C.same]

def ranks (C : Sides V) (T : Module.End ℂ V) (i : ℕ) : Signs :=
  (finrank ℂ (image C T i true),finrank ℂ (image C T i false))

def signature (C : Sides V) : Signs :=
  (finrank ℂ (range (C.p true)),finrank ℂ (range (C.p false)))

theorem ranks_zero (C : Sides V) (T : Module.End ℂ V) : ranks C T 0 = signature C := by
  rfl

end BMSZ.TypeA.Induction.Graded
