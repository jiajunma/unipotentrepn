import CombUnipotent.Analysis.IntegralLeviSourceSum

/-! # Output sign multiplicities in the actual joint quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical
universe u
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type u} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}


open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {b : Kind}

omit [FiniteDimensional ℂ W]

theorem Splitting.output (L : Splitting d (C.momentRight D f) b η)
    (t : PolarOrbit.Cover H C) :
    ∃ Q : Module.Basis {i // Survives s f (L.e i).action} ℂ (Output d t f),
      ∀ i, Q i = (moving (d.joint t f)).mkQ (L.B i.val) := by
  refine diagonal_quotient L.B
    (a := fun i (l : s.stabilizer f) ↦ s.vacuum l.val * (L.e i).action l.val)
    (fun i l ↦ ?_) (fun i ↦ Iff.rfl)
  rw [Polarized.Compatible.joint,MonoidHom.coe_mk,OneHom.coe_mk,
    LinearMap.smul_apply,L.scalar,mul_smul]

theorem Splitting.output_sum (L : Splitting d (C.momentRight D f) b η)
    (T : RowTests (dualCover t) (C.momentLeft D f)) {k : Kind}
    (hr : Realizes C k) (hR : Fits C (C.momentLeft D f) R)
    (hF : Fits C (C.momentLeft D f) F) (ht : MYD.Typed k F)
    (ν : H →* ℂ) {l : T.rows → G} (hl : ∀ j, s.Matches t f (l j) (T.lift j)) :
    (weight T ν R).value (fun j ↦ actionAt d (hl j)) F.marked =
      ∑ i, if Survives s f (L.e i).action ∧ testValues T ν
        (fun j ↦ t.vacuum (T.lift j) * s.vacuum (l j) * (L.e i).action (l j)) F
        then 1 else 0 := by
  obtain ⟨Q,hQ⟩ := L.output t
  let X i := Survives s f (L.e i).action
  let a i j := t.vacuum (T.lift j) * s.vacuum (l j) * (L.e i).action (l j)
  let A (j) := actionAt d (hl j)
  have he (i : Subtype X) (j) : A j (Q i) = a i.val j • Q i := by
    rw [hQ,show A j = actionAt d (hl j) from rfl,PolarOrbit.action_mk,L.scalar,← mul_smul,
      map_smul]
  rw [diagonal_weight Q T hr hR hF ht ν (w := A) (a := fun i ↦ a i.val) he]
  rw [← Finset.sum_subtype (p := X) (F := inferInstance) (Finset.univ.filter X)
    (by simp) (fun i ↦ if testValues T ν (a i) F then (1:ℤ) else 0),Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  change (if X i then (if testValues T ν (a i) F then (1:ℤ) else 0) else 0) =
    if X i ∧ testValues T ν (a i) F then 1 else 0
  by_cases hi : X i <;> simp [hi]

end BMSZ.Analysis.SectionTen.Moment.Cycle
