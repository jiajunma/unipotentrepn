import CombUnipotent.Unitary.Series

/-! # A unit upper bound at one orbit forces irreducibility -/

noncomputable section

namespace BMSZ.Theory.UnitaryLift
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.UnitaryFock
open Module LinearMap

variable {G R : Type} [Group G] {P : R → Action G} {cw : Set R}
  {B : R → Prop} {C : R → SYD → ℕ} {F : SYD} {x : R}

/-- The upper bound allows the zero module. -/
def AtMost (a : SYD → ℕ) (F : SYD) := ∀ E, 0 < a E → E = F ∧ a E ≤ 1

def Single (a : SYD → ℕ) (F : SYD) := AtMost a F ∧ a F = 1

theorem single_unique {a : SYD → ℕ} {E : SYD} (h : Single a F) (k : Single a E) : E = F :=
  (h.1 E (by rw [k.2]; decide)).1

/-- B specifies an infinitesimal character and an associated variety
bound. C gives the ranks of the associated character on the top orbits. -/
structure TopTheory (P : R → Action G) (cw : Set R) (B : R → Prop)
    (C : R → SYD → ℕ) : Prop where
  exact : ∀ {u x y}, u ∈ cw → x ∈ cw → y ∈ cw → ShortExact (P u) (P x) (P y) →
    B x → B u ∧ B y ∧ ∀ E, C x E = C u E + C y E
  visible : ∀ {y}, y ∈ cw → B y → (P y).Simple → ∃ E, 0 < C y E

namespace TopTheory
variable (D : TopTheory P cw B C)
include D

theorem detect (s : Series P cw x) (hx : B x) (hn : Nontrivial (P x).V) :
    ∃ E, 0 < C x E := by
  cases s with
  | zero he => exact False.elim ((not_nontrivial _) hn)
  | step hu hx' hy e sy _ =>
    obtain ⟨_,by',he⟩ := D.exact hu hx' hy e hx
    obtain ⟨E,hE⟩ := D.visible hy by' sy
    exact ⟨E,by rw [he]; omega⟩

theorem irreducible (s : Series P cw x) (hx : B x)
    (hn : Nontrivial (P x).V) (h : AtMost (C x) F) :
    (P x).Simple ∧ Single (C x) F := by
  cases s with
  | zero he => exact False.elim ((not_nontrivial _) hn)
  | @step u x y hu hx' hy e sy su =>
    obtain ⟨bu,by',he⟩ := D.exact hu hx' hy e hx
    obtain ⟨E,hyE⟩ := D.visible hy by' sy
    obtain ⟨rfl,hE⟩ := h E (by rw [he]; omega)
    have hh := he E
    refine ⟨e.simple ?_ sy,h,by omega⟩
    by_contra! hne
    obtain ⟨L,hl⟩ := D.detect su bu hne
    obtain ⟨rfl,_⟩ := h L (by rw [he]; omega)
    omega

end TopTheory

end BMSZ.Theory.UnitaryLift
