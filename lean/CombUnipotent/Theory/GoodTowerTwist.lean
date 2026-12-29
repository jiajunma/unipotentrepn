import CombUnipotent.Theory.TypeAPacketMatch
import CombUnipotent.Theory.GoodTowerAtlas

/-! # Quadratic twists act on class labels -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

variable {G α : Type} [Group G] {X Y Z : Action G}

def twist (χ : G →* ℂ) (X : Action G) : Action G :=
  GLUnitary.twist (MonoidHom.id G) χ X

def twisted {χ : G →* ℂ} (m : Action.Match (twist χ X) Y) : CharacterIso X Y χ :=
  ⟨equivalence (X := twist χ X) m,fun g v ↦ intertwines m g v⟩

def twice {χ : G →* ℂ} (h : ∀ g, χ g * χ g = 1)
    (m : CharacterIso X Y χ) (n : CharacterIso Y Z χ) : Action.Match X Z := by
  refine matchOfEquiv (m.e.trans n.e) ?_
  intro g v
  simp only [ContinuousLinearEquiv.trans_apply]
  rw [← n.comm,← m.comm,map_smul m.e,← mul_smul,h,one_smul]

namespace Representatives
variable {P : α → Action G} {I : Set α} (A : Representatives P I)
  (χ : G →* ℂ)

/-- Stability of the ordinary category under the specified character.
The property concerns actions before passing to the class labels. -/
def Closed : Prop := ∀ X ∈ A.cw, twist χ X ∈ A.cw

namespace Closed
variable {A χ} (h : A.Closed χ)

def label (a : α) : α :=
  if ha : a ∈ I then A.label (h _ (A.member _ ha)) else a

theorem label_valid (a : α) : a ∈ I ↔ h.label a ∈ I := by
  by_cases ha : a ∈ I
  · rw [label,dite_eq_left ha]
    exact iff_of_true ha (A.valid _)
  · rw [label,dite_eq_right ha]

def model (a : α) (ha : a ∈ I) : CharacterIso (P a) (P (h.label a)) χ := by
  rw [label,dite_eq_left ha]
  exact twisted (A.comparison (h _ (A.member _ ha)))

theorem involution (hc : ∀ g, χ g * χ g = 1) : Function.Involutive h.label := by
  intro a
  by_cases ha : a ∈ I
  · have hb := (h.label_valid a).mp ha
    exact (A.separate _ ha _ ((h.label_valid _).mp hb)
      ⟨twice hc (h.model a ha) (h.model _ hb)⟩).symm
  · rw [show h.label a = a by rw [label,dite_eq_right ha]]
    rw [label,dite_eq_right ha]

def permutation (hc : ∀ g, χ g * χ g = 1) : α ≃ α :=
  ⟨h.label,h.label,h.involution hc,h.involution hc⟩

end Closed
end Representatives

variable {T : Tower} {s : Kind} {z : Signs}

def character (A : Atlas T) (χ : T.G s z →* ℂ)
    (hc : ∀ g, χ g * χ g = 1) (h : (A s z).Closed χ) : CharacterOp T s z where
  χ := χ
  perm := h.permutation hc
  cw := h.label_valid
  model := h.model

def identity (T : Tower) (s : Kind) (z : Signs) : CharacterOp T s z where
  χ := 1
  perm := Equiv.refl _
  cw _ := Iff.rfl
  model a _ := ⟨ContinuousLinearEquiv.refl ℂ _,fun g v ↦ by
    change (1 : ℂ) • (T.rep s z a).act g v = (T.rep s z a).act g v
    rw [one_smul]⟩

end BMSZ.Theory.GoodTower
