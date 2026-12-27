import CombUnipotent.Moment.Pair

/-! # Lemma 4.3 and the full moment orbit (4.17) on complex points -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Mode
open ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable (m : Mode) [FiniteDimensional ℂ V]

def Attained (e : Module.End ℂ V) :=
  m.orbit C e ⊆ C.momentLeft D '' m.domain C D

theorem attained_iff (hd : C.IsHoweDual D) (e : Module.End ℂ V) :
    m.Attained C D e ↔ ∃ f, m.Fibre C D e f := by
  constructor
  · intro h
    obtain ⟨g,hg,he⟩ := h (show e ∈ m.orbit C e from ⟨1,(m.group C).one_mem,rfl⟩)
    rw [← he]
    exact m.regularize C D hd hg
  · rintro ⟨f,hf⟩ _ ⟨a,ha,rfl⟩
    have h := m.transport C D ha (m.group D).one_mem hf
    exact ⟨_,h.1,h.2.1⟩

variable [FiniteDimensional ℂ W]

/-- Exact on complex points with closed affine models and regular structure maps.
Projection to the second block inverts the inclusion on its image. -/
structure Exact (f : V →ₗ[ℂ] W) : Prop where
  right_closed : AffineGroup (matrix (m.right C D f))
  middle_closed : AffineGroup (m.blocks C D f)
  left_closed : AffineGroup (matrix (m.central C (C.momentLeft D f)))
  inclusion : AffineHom (matrix (m.right C D f)) (m.blocks C D f) (m.includeRight C D f)
  projection : AffineHom (m.blocks C D f) (matrix (m.central C (C.momentLeft D f)))
    (m.project C D f)
  second : ∀ b, (m.blocks C D f (m.includeRight C D f b)).2 = matrix (m.right C D f) b
  injective : Function.Injective (m.includeRight C D f)
  kernel : Function.MulExact (m.includeRight C D f) (m.project C D f)
  onto : Function.Surjective (m.project C D f)

theorem exact_at (hd : C.IsHoweDual D) {e : Module.End ℂ V} {g : V →ₗ[ℂ] W}
    (hg : g ∈ m.over C D e) : m.Exact C D g := by
  obtain ⟨hp,_,hn⟩ := (m.over_iff C D).mp hg
  obtain ⟨hi,hk,hs⟩ := m.short_exact C D hd hp hn
  exact ⟨m.affine_right C D g,m.affine_stabilizer C D g,m.affine_central C _,
    m.regular_include C D g,m.regular_project C D g,fun _ ↦ rfl,hi,hk,hs⟩

/-- Specialize to the graded mode for (4.14) and (4.15), and the full mode
for (4.16) and (4.17). No nilpotence assumption is needed for transitivity. -/
theorem lemma_4_3 (hd : C.IsHoweDual D) {e : Module.End ℂ V} (h : m.Attained C D e) :
    ∃ f, m.Fibre C D e f ∧
      (∀ g, g ∈ m.over C D e ↔ ∃ a ∈ m.group C, ∃ b ∈ m.group D, howeAction (a,b) f = g) ∧
      (∀ g ∈ m.over C D e, m.Exact C D g) ∧
      C.momentRight D '' m.over C D e = m.orbit D (C.momentRight D f) ∧
      (IsNilpotent e ↔ IsNilpotent (C.momentRight D f)) := by
  obtain ⟨f,hf⟩ := (m.attained_iff C D hd e).mp h
  exact ⟨f,hf,fun _ ↦ m.one_orbit C D hd hf,fun _ ↦ m.exact_at C D hd,
    m.descent C D hd hf,hf.2.1 ▸ C.isNilpotent_momentLeft_iff D f⟩

end Mode

end BMSZ.Moment
