import CombUnipotent.Moment.Fibres

/-! # The regular inverse image of a moment orbit and its descent -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Mode
open ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable (m : Mode) [FiniteDimensional ℂ V]
  {e : Module.End ℂ V} {f g : V →ₗ[ℂ] W} {a : V ≃ₗ[ℂ] V} {b : W ≃ₗ[ℂ] W}

theorem transport (ha : a ∈ m.group C) (hb : b ∈ m.group D) (hf : m.Fibre C D e f) :
    m.Fibre C D (a.conj e) (howeAction (a,b) f) := by
  have hl := C.momentLeft_howeAction D (m.subgroup C ha) (m.subgroup D hb) f
  refine ⟨(m.stable C D ha hb f).mpr hf.1,hl.trans (congrArg a.conj hf.2.1),?_⟩
  have h := (C.range_nondegenerate_iff D f).mp hf.2.2
  rw [C.range_nondegenerate_iff D,hl]
  ext x
  rw [mem_ker,mem_ker,howeAction_apply,LinearEquiv.conj_apply_apply,
    map_eq_zero_iff b b.injective,map_eq_zero_iff a a.injective,← mem_ker,h,mem_ker]

def over (e : Module.End ℂ V) : Set (V →ₗ[ℂ] W) :=
  {g | ∃ a ∈ m.group C, m.Fibre C D (a.conj e) g}

def orbit (e : Module.End ℂ V) : Set (Module.End ℂ V) :=
  {u | ∃ a ∈ m.group C, a.conj e = u}

theorem over_iff : f ∈ m.over C D e ↔
    f ∈ m.domain C D ∧ C.momentLeft D f ∈ m.orbit C e ∧
    (D.B.restrict (range f)).Nondegenerate := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨h.1,⟨a,ha,h.2.1.symm⟩,h.2.2⟩
  · rintro ⟨hf,⟨a,ha,he⟩,hn⟩
    exact ⟨a,ha,hf,he.symm,hn⟩

variable [FiniteDimensional ℂ W]

theorem lift (hd : C.IsHoweDual D) (ha : a ∈ m.group C)
    (hf : m.Fibre C D e f) (hg : m.Fibre C D (a.conj e) g) :
    ∃ b ∈ m.group D, howeAction (a,b) f = g := by
  have ht := m.transport C D ha (m.group D).one_mem hf
  obtain ⟨b,hb,h⟩ := m.transitive C D hd ht hg
  exact ⟨b,hb,LinearMap.ext h⟩

theorem one_orbit (hd : C.IsHoweDual D) (hf : m.Fibre C D e f) :
    g ∈ m.over C D e ↔ ∃ a ∈ m.group C, ∃ b ∈ m.group D, howeAction (a,b) f = g := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,m.lift C D hd ha hf h⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,ha,m.transport C D ha hb hf⟩

theorem descent (hd : C.IsHoweDual D) (hf : m.Fibre C D e f) :
    C.momentRight D '' m.over C D e = m.orbit D (C.momentRight D f) := by
  ext u
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := (m.one_orbit C D hd hf).mp hg
    exact ⟨b,hb,(C.momentRight_howeAction D (m.subgroup C ha) (m.subgroup D hb) f).symm⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨howeAction (1,b) f,⟨1,(m.group C).one_mem,m.transport C D (m.group C).one_mem hb hf⟩,
      C.momentRight_howeAction D C.isometryGroup.one_mem (m.subgroup D hb) f⟩

end Mode

end BMSZ.Moment
