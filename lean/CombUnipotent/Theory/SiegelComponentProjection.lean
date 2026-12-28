import CombUnipotent.Theory.SiegelComponentSmooth

/-! # The projection obtained from the full smooth compact realization -/

noncomputable section

namespace BMSZ.Theory.SiegelComponent
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} (B : ScalarSection u ψ L)

variable (hc : Continuous (determinant R))

theorem crossing (k : u.frame.native.large.comap R.native.K.subtype) :
    determinant R k.val = 1 := by
  let p := u.frame.native
  have h : Keeps (nativeFrame p).X (rep R k.val.val) := (p.parabolic _).mp k.prop
  exact SiegelBoundary.full_one (nativeFrame p) h k.val.prop

include hc in
theorem exists_piece (x : L.X) :
    ∃ y : L.X, ∀ a, B.compact y a = mask (determinant R) a * B.compact x a := by
  let f : C(R.native.K,ℂ) := ⟨fun a ↦ mask (determinant R) a * B.compact x a,
    ((continuous_const.add hc).div_const _).mul (B.compact x).continuous⟩
  obtain ⟨hs,he⟩ := (B.full (B.compact x)).mp ⟨x,rfl⟩
  suffices hf : f ∈ Set.range B.compact by
    obtain ⟨y,hy⟩ := hf
    exact ⟨y,fun a ↦ (congrFun (congrArg DFunLike.coe hy) a)⟩
  apply (B.full _).mpr
  refine ⟨fun n ↦ smooth (determinant_square R) hc _ n (hs n),?_⟩
  intro k a
  change mask (determinant R) (k.val*a) * B.compact x (k.val*a) =
    _ * (mask (determinant R) a * B.compact x a)
  rw [mask,map_mul (determinant R),crossing k,one_mul,he k,mask,mul_left_comm]

def projection : Module.End ℂ L.X where
  toFun x := (exists_piece B hc x).choose
  map_add' x y := by
    apply B.inj
    ext1 a
    rw [(exists_piece B hc (x+y)).choose_spec,map_add,map_add,add_apply,add_apply,
      (exists_piece B hc x).choose_spec,(exists_piece B hc y).choose_spec,mul_add]
  map_smul' c x := by
    apply B.inj
    ext1 a
    rw [(exists_piece B hc (c • x)).choose_spec,map_smul,map_smul,smul_apply,smul_apply,
      (exists_piece B hc x).choose_spec,RingHom.id_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem projected (x : L.X) (a) :
    B.compact (projection B hc x) a = mask (determinant R) a * B.compact x a :=
  (exists_piece B hc x).choose_spec a

theorem equivariant : Equivariant L (determinant R) (projection B hc) := by
  intro k hk v
  apply B.inj
  ext1 a
  rw [SiegelBarrier.shift,projected,projected,SiegelBarrier.shift,mask,mask,map_mul (determinant R),hk,mul_one]

end BMSZ.Theory.SiegelComponent
