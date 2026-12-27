import CombUnipotent.Moment.Projection

/-! # The regular parts of (4.14) and (4.17) in common coordinates -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

inductive Mode where
  | full
  | graded

namespace Mode
open ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

def group : Mode → Subgroup (V ≃ₗ[ℂ] V)
  | .full => C.isometryGroup
  | .graded => C.complexK

def domain : Mode → Submodule ℂ (V →ₗ[ℂ] W)
  | .full => ⊤
  | .graded => C.polarization D

def multiplier : Mode → ℂ
  | .full => 1
  | .graded => D.d

def target : (m : Mode) → Space D.ε (m.multiplier D) W
  | .full => Space.plain D
  | .graded => Space.graded D

def source : Mode → Module.End ℂ V
  | .full => 1
  | .graded => -C.S

variable (m : Mode)

theorem form : (m.target D).B = D.B := by cases m <;> rfl

theorem subgroup : m.group C ≤ C.isometryGroup := by
  cases m
  · exact le_rfl
  · exact inf_le_left

theorem member (b : W ≃ₗ[ℂ] W) :
    (m.target D).Isometry (m.target D) b ↔ b ∈ m.group D := by
  cases m
  · exact Space.plain_iff D b
  · exact Space.graded_iff D b

theorem involution (x : V) : m.source C (m.source C x) = x := by
  cases m
  · rfl
  · simp [source,C.S_sq]

theorem domain_iff (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    f ∈ m.domain C D ↔ ∀ x, (m.target D).S (f x) = f (m.source C x) := by
  cases m with
  | full => exact ⟨fun _ _ ↦ rfl,fun _ ↦ Submodule.mem_top⟩
  | graded => simp only [target,Space.graded,source,domain,C.mem_polarization_iff D hd,
      LinearMap.neg_apply,map_neg]

theorem stable {a : V ≃ₗ[ℂ] V} {b : W ≃ₗ[ℂ] W}
    (ha : a ∈ m.group C) (hb : b ∈ m.group D) (f : V →ₗ[ℂ] W) :
    howeAction (a,b) f ∈ m.domain C D ↔ f ∈ m.domain C D := by
  cases m
  · exact iff_of_true Submodule.mem_top Submodule.mem_top
  · exact C.howeAction_mem_polarization_iff D ha hb f

variable [FiniteDimensional ℂ V]

def Fibre (e : Module.End ℂ V) (f : V →ₗ[ℂ] W) :=
  f ∈ m.domain C D ∧ C.momentLeft D f = e ∧ (D.B.restrict (range f)).Nondegenerate

theorem same_moment (f g : V →ₗ[ℂ] W) :
    C.momentLeft D f = C.momentLeft D g ↔ ∀ x y, D.B (f x) (f y) = D.B (g x) (g y) := by
  have he (u : V →ₗ[ℂ] W) (x y) : C.B x (C.momentLeft D u y) = D.B (u x) (u y) :=
    C.bilAdjoint_spec D u x (u y)
  constructor
  · intro h x y
    rw [← he,← he,h]
  · intro h
    ext y
    exact C.form_ext_right (fun x ↦ by rw [he,he,h])

theorem regularize (hd : C.IsHoweDual D) {f : V →ₗ[ℂ] W} (hf : f ∈ m.domain C D) :
    ∃ g, m.Fibre C D (C.momentLeft D f) g := by
  obtain ⟨g,hg,he,hn⟩ := (m.target D).resolve f (m.involution C)
    ((m.domain_iff C D hd f).mp hf)
  rw [form] at he hn
  exact ⟨g,(m.domain_iff C D hd _).mpr hg,(same_moment C D g f).mpr he,hn⟩

theorem transitive [FiniteDimensional ℂ W] (hd : C.IsHoweDual D)
    {e : Module.End ℂ V} {f g : V →ₗ[ℂ] W} (hf : m.Fibre C D e f) (hg : m.Fibre C D e g) :
    ∃ b ∈ m.group D, ∀ x, b (f x) = g x := by
  obtain ⟨b,hb,h⟩ := (m.target D).gram_move ((m.domain_iff C D hd _).mp hf.1)
    ((m.domain_iff C D hd _).mp hg.1) (by rw [form]; exact hf.2.2)
    (by rw [form]; exact hg.2.2)
    (by rw [form]; exact (same_moment C D _ _).mp (hf.2.1.trans hg.2.1.symm))
  exact ⟨b,(m.member D b).mp hb,h⟩

end Mode

end BMSZ.Moment
