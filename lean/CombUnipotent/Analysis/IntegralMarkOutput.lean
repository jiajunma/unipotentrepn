import CombUnipotent.Analysis.IntegralMarkLine

/-! # Action of a target stabilizer on the coinvariant line -/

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

omit [FiniteDimensional ℂ W]

def actionAt (d : Polarized.Compatible s u) (m : s.Matches t f i k) : Module.End ℂ (Output d t f) :=
  let B := moving (d.joint t f)
  let A := (t.vacuum k * s.vacuum i) • d.fibre m.inverse.centralizes
  have h : B ≤ B.comap A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,x,_,rfl⟩
    obtain ⟨l',hl⟩ := d.normalizes m (t.vacuum k * s.vacuum i) l
    change A (d.joint t f l x - x) ∈ B
    rw [map_sub,show A (d.joint t f l x) = d.joint t f l' (A x) from hl x]
    exact diff_mem _ _ Submodule.mem_top
  B.mapQ B A h

theorem action_mk (d : Polarized.Compatible s u) (m : s.Matches t f i k)
    (x : Fibre M (C.momentRight D f)) :
    actionAt d m ((moving (d.joint t f)).mkQ x) =
      (moving (d.joint t f)).mkQ ((t.vacuum k * s.vacuum i) • d.fibre m.inverse.centralizes x) := rfl

theorem independent (d : Polarized.Compatible s u) {j : G}
    (m : s.Matches t f i k) (m' : s.Matches t f j k) : actionAt d m = actionAt d m' := by
  let l : s.stabilizer f := ⟨i * j⁻¹,by
    intro v
    rw [map_mul,mul_apply_eq_comp,m'.inverse,m,map_inv]
    exact congrArg f ((t.rep k).apply_symm_apply v)⟩
  have hl : l.val * j = i := inv_mul_cancel_right _ _
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (moving (d.joint t f)).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (multiple M (point (C.momentRight D f)).asIdeal).mkQ_surjective y
  rw [action_mk,action_mk,d.fibre_mk,d.fibre_mk]
  let U := multiple M (point (C.momentRight D f)).asIdeal
  let w := (t.vacuum k * s.vacuum j) • U.mkQ (u j y)
  have hw : d.joint t f l w = (t.vacuum k * s.vacuum i) • U.mkQ (u i y) := by
    rw [show w = _ from rfl,map_smul,d.joint_mk,← d.mul,hl,mul_smul,mul_smul,smul_comm (s.vacuum j),
      ← mul_smul (s.vacuum l.val),← map_mul,hl]
  rw [← hw]
  exact (Submodule.Quotient.eq _).mpr (diff_mem _ _ Submodule.mem_top)

theorem Line.action (L : Line d (C.momentRight D f) χ) (m : s.Matches t f i k)
    (x : Output d t f) :
    actionAt d m x = (t.vacuum k * s.vacuum i * χ i) • x := by
  obtain ⟨x,rfl⟩ := (moving (d.joint t f)).mkQ_surjective x
  rw [action_mk,L.scalar,← mul_smul,map_smul]

/-- The actual quotient is nonzero, and every target determinant test acts
with the sign prescribed by F, including the genuine factor ν. -/
def HasMark (d : Polarized.Compatible s u) (t : Cover H C) (ν : H →* ℂ)
    (F : ILS) (f : V →ₗ[ℂ] W) :=
  Nontrivial (Output d t f) ∧
    ∀ n a, C.d = (-1:ℂ)^n → cell F n a ≠ 0 → ∀ i k, (m : s.Matches t f i k) →
      Probe C (C.momentLeft D f) (t.rep k) n a →
      ∀ x : Output d t f, actionAt d m x = (ν k * signBit (cell F n a)) • x

theorem Line.hasMark_iff (L : Line d (C.momentRight D f) χ) [FiniteDimensional ℂ W]
    (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) :
    HasMark d t ν F f ↔ ReadAt s t ν χ F f := by
  constructor
  · rintro ⟨h,ht⟩
    refine ⟨(L.survives_iff t).mp h,fun n a hc ha i k m _ hq ↦ ?_⟩
    obtain ⟨x,hx⟩ := exists_ne (0 : Output d t f)
    have he := ht _ _ hc ha i k m hq x
    rw [L.action m] at he
    exact smul_left_injective ℂ hx he
  rintro ⟨h,ht⟩
  refine ⟨(L.survives_iff t).mpr h,fun n a hc ha i k m hq x ↦ ?_⟩
  obtain ⟨j,m',hp⟩ := m.plain_partner hd hf hk
  rw [independent d m m',L.action,show _ = _ from ht n a hc ha _ _ m' hp hq]

end BMSZ.ClassicalSpace.PolarOrbit
