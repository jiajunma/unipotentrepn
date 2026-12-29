import CombUnipotent.Howe.CenterNorm

/-!
# The square of the Pfaffian under a highest coefficient

Use the value of the square on the indexed center. There is no
choice of sign for a square root in this argument. In particular
the extra central generator vanishes in rank zero and off type D.
-/

noncomputable section
namespace BMSZ.Howe.CenterIndex
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.RootDensity
open Theory Theory.GoodOscillator Theory.Paper.Howe BMSZ.Howe.CenterTransfer
open Theory.GoodCoinvariant Theory.GoodParameter Theory.GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open BMSZ.Howe.CenterIndex
variable {D : LocalData} {M : Models} {s : Kind} {z : Orbit.Signs} {f : RealForm D M s z}
  (u : AtGroup f)

theorem pfaffian_square {l : List ℂ} (hl : l.length = f.base.sig.dim/2)
    {F : Dual ℂ f.R} (h : Highest u.roots l F) :
    F f.F.w.val ^ 2 =
      if (s = .D ∨ s = .Dstar) ∧ f.base.sig.dim ≠ 0 then l.prod ^ 2 else 0 := by
  obtain ⟨i,hi⟩ := f.F.square
  have he : F (f.F.inv i).val = f.hc l hl (f.F.inv i) := by
    rw [f.input,f.eval]
    exact h.eval u.harishChandra hl i
  rw [hi,Subalgebra.coe_mul,highest_product h,map_mul] at he
  rw [pow_two,he,← pow_two,f.product]

include u in
theorem inactive_pfaffian (hn : ¬ ((s = .D ∨ s = .Dstar) ∧ f.base.sig.dim ≠ 0)) :
    f.F.w.val = 0 := by
  apply whole_separation u
  intro l hl F h
  have he := pfaffian_square u hl h
  rw [ite_eq_right hn] at he
  exact sq_eq_zero_iff.mp he

theorem indexed_zero (F : Subalgebra.center ℂ f.R) (h : f.F.w.val = 0) :
    F ∈ Theory.GoodOscillator.invariant f.F := by
  obtain ⟨a,ha,b,hb,rfl⟩ := split_center f.F F
  have hw : f.F.w = 0 := Subtype.ext h
  rwa [hw,mul_zero,add_zero]

include u in
theorem fixed_extra {σ : f.R ≃ₐ[ℂ] f.R}
    (ha : ∀ i, σ (f.F.inv i).val = (f.F.inv i).val)
    (hw : σ f.F.w.val ≠ f.F.w.val)
    (x : Subalgebra.center ℂ f.R) (hx : σ x.val = x.val) :
    x ∈ Theory.GoodOscillator.invariant f.F := by
  let := chart_domain u.realization
  obtain ⟨a,ha',b,hb,rfl⟩ := split_center f.F x
  obtain ⟨i,rfl⟩ := u.indexes a ha'
  obtain ⟨j,rfl⟩ := u.indexes b hb
  rw [Subalgebra.coe_add,Subalgebra.coe_mul,map_add,map_mul,ha,ha] at hx
  have hb0 : (f.F.inv j).val = 0 := by
    have hz : (f.F.inv j).val * (σ f.F.w.val - f.F.w.val) = 0 := by
      rw [mul_sub,sub_eq_zero]
      exact add_left_cancel hx
    exact (eq_zero_or_eq_zero_of_mul_eq_zero hz).resolve_right (sub_ne_zero.mpr hw)
  rwa [show f.F.inv j = 0 from Subtype.ext hb0,zero_mul,add_zero]

end BMSZ.Howe.CenterIndex
