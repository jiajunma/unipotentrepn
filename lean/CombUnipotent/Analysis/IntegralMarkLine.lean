import CombUnipotent.Analysis.IntegralMarkRules

/-! # The line, zero and its character in the actual coinvariant fibre -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type*} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}

/-- Input that the source fibre of an orbit bundle is a line of character χ. -/
structure Line (d : Polarized.Compatible s u) (y : Module.End ℂ W) (χ : G → ℂ) where
  trivialization : Fibre M y ≃ₗ[ℂ] ℂ
  scalar : ∀ (i : G) (h : (s.rep i⁻¹).conj y = y) (x : Fibre M y),
    d.fibre h x = χ i • x

abbrev Output (d : Polarized.Compatible s u) (t : Cover H C) (f : V →ₗ[ℂ] W) :=
  Fibre M (C.momentRight D f) ⧸ moving (d.joint t f)

namespace Line

omit [FiniteDimensional ℂ W]

variable (L : Line d (C.momentRight D f) χ)

include L in
theorem joint_scalar (t : Cover H C) (l : s.stabilizer f) (x : Fibre M (C.momentRight D f)) :
    d.joint t f l x = (s.vacuum l.val * χ l.val) • x := by
  rw [Polarized.Compatible.joint,MonoidHom.coe_mk,OneHom.coe_mk,LinearMap.smul_apply,L.scalar,
    mul_smul]

include L in
theorem free_line (t : Cover H C) (hs : Survives s f χ) : moving (d.joint t f) = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨l,x,_,rfl⟩
  rw [L.joint_scalar t,hs,one_smul,sub_self]
  exact Submodule.zero_mem _

include L in
theorem zero_line (t : Cover H C) (hs : ¬ Survives s f χ) : moving (d.joint t f) = ⊤ := by
  unfold Survives at hs
  push Not at hs
  obtain ⟨l,hl⟩ := hs
  apply eq_top_iff.mpr
  intro x _
  have hm := diff_mem (d.joint t f) l (T := ⊤) (y := x) Submodule.mem_top
  have h (a : ℂ) : a • x - x = (a-1) • x := by rw [sub_smul,one_smul]
  rw [L.joint_scalar t,h] at hm
  simpa [sub_ne_zero.mpr hl] using
    (moving (d.joint t f)).smul_mem (s.vacuum l.val * χ l.val - 1)⁻¹ hm

def outputEquiv (L : Line d (C.momentRight D f) χ) (t : Cover H C) (hs : Survives s f χ) :
    Output d t f ≃ₗ[ℂ] ℂ :=
  (Submodule.quotEquivOfEq _ _ (L.free_line t hs)).trans
    ((Submodule.quotEquivOfEqBot _ rfl).trans L.trivialization)

include L in
theorem survives_iff (t : Cover H C) : Nontrivial (Output d t f) ↔ Survives s f χ := by
  constructor
  · intro h
    obtain ⟨x,y,hxy⟩ := h.exists_pair_ne
    by_contra hs
    obtain ⟨x,rfl⟩ := (moving (d.joint t f)).mkQ_surjective x
    obtain ⟨y,rfl⟩ := (moving (d.joint t f)).mkQ_surjective y
    exact hxy (Submodule.Quotient.eq _ |>.mpr (by rw [L.zero_line t hs]; exact Submodule.mem_top))
  intro hs
  exact (L.outputEquiv t hs).symm.injective.nontrivial

end Line

end BMSZ.ClassicalSpace.PolarOrbit
