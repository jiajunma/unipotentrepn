import CombUnipotent.Analysis.IntegralCycleReflectionCurve

/-! # The determinant powers of the two vacuum characters in Lemma 8.23 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Orbit.SYD Graded
open scoped Classical

variable {V W G H : Type*} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {C : ClassicalSpace V} {D : ClassicalSpace W}
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C}
  {η : G →* ℂ} {ν : H →* ℂ} {γ : RootType} {b : Kind} {w z : Signs}

def VacuumSquares (s : PolarOrbit.Cover G D) (t : PolarOrbit.Cover H C) (w z : Signs) :=
  (∀ i, s.vacuum i ^ 2 = gradeDet D (s.rep i) 1 ^ ((z.1:ℤ) - z.2)) ∧
  (∀ j, t.vacuum j ^ 2 = gradeDet C (t.rep j) 1 ^ ((w.2:ℤ) - w.1))

private theorem square_power (x : ℂ) (j : ℤ) : (x ^ j) ^ 2 = x ^ (j * 2) := by
  rw [zpow_mul,zpow_ofNat]

private theorem square_half (x : ℂ) (j : ℤ) : (x ^ j) ^ 2 = (x ^ 2) ^ j := by
  rw [square_power,mul_comm,zpow_mul,zpow_ofNat]

theorem ordinary_squares (v : Vacuum s t γ w z η ν)
    (hw : RootDensity.Valid (ordinary γ).dual w.1 w.2)
    (hz : RootDensity.Valid (ordinary γ) z.1 z.2) : VacuumSquares s t w z := by
  constructor
  · intro i
    have hl := v.left i
    cases γ <;> simp only [ordinary,RootDensity.Valid,reduceCtorEq,or_self,
      or_true,true_or,ite_true,ite_false] at hl hz
    · rw [hl.1,square_half,hl.2]
    · rw [hl.1,square_half,hl.2]
    · rw [hl.1,hz,sub_self,zpow_zero,one_pow]
    · rw [hl.1,square_power]
      congr 1
      omega
    · rw [hl.1,hz,sub_self,zpow_zero,one_pow]
  intro j
  have hr := v.right j
  cases γ <;> simp only [ordinary,Kind.dual,RootDensity.Valid,reduceCtorEq,or_self,
    or_true,true_or,ite_true,ite_false] at hr hw
  · rw [hr.1,hw,sub_self,zpow_zero,one_pow]
  · rw [hr.1,hw,sub_self,zpow_zero,one_pow]
  · rw [hr.1,square_power]
    congr 1
    omega
  · rw [hr.1,hw,sub_self,zpow_zero,one_pow]
  · rw [hr.1,square_half,hr.2,neg_sub]

theorem star_squares (v : StarVacuum s t) (hr : Realizes D b.dual) (hq : quaternionic b)
    (hw : RootDensity.Valid b.dual D.gradingSignature.1 D.gradingSignature.2)
    (hz : RootDensity.Valid b C.gradingSignature.1 C.gradingSignature.2) :
    VacuumSquares s t D.gradingSignature C.gradingSignature := by
  cases b <;> try contradiction
  · have hd : D.d = -1 := hr.1
    exact ordinary_squares (v.cStar hd) hw (by
      change (_ + _) % 2 = 0
      change _ % 2 = 0 ∧ _ % 2 = 0 at hz
      omega)
  · have hd : D.d = 1 := hr.1
    exact ordinary_squares (v.dStar hd) (by
      change (_ + _) % 2 = 0
      change _ % 2 = 0 ∧ _ % 2 = 0 at hw
      omega) hz

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {f : V →ₗ[ℂ] W} {p : Module.End ℂ V} {q : Module.End ℂ W}
  {k : ℂ → H} {l : ℂ → G} {xs : DualPart}

theorem VacuumSquares.derivative
    (h : VacuumSquares s t D.gradingSignature C.gradingSignature)
    (m : Joint C D f p q) (hk : Curve (dualCover t) (C.momentLeft D f) p k)
    (hl : Curve s (C.momentRight D f) q l) :
    UnitDerivative (fun z ↦ (t.vacuum (k z) * s.vacuum (l z)) ^ 2)
      (vacuumTwice C D p q) := by
  have h₁ := (hk.grade m.first 1).intPow
    ((D.gradingSignature.2:ℤ) - D.gradingSignature.1)
  have h₂ := (hl.grade m.second 1).intPow
    ((C.gradingSignature.1:ℤ) - C.gradingSignature.2)
  simp only [mul_pow,h.1,h.2,vacuumTwice]
  simpa only [Int.cast_sub,Int.cast_natCast,dualCover] using h₁.mul h₂

theorem output_derivative
    (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hx : HasColumns (C.momentLeft D f) xs)
    (hy : Below (C.momentRight D f) (DualPart.momentDescent xs (finrank ℂ W)))
    (h : DualPart.RegularDescent xs (finrank ℂ W))
    (hv : VacuumSquares s t D.gradingSignature C.gradingSignature)
    (m : Joint C D f p q) (hk : Curve (dualCover t) (C.momentLeft D f) p k)
    (hl : Curve s (C.momentRight D f) q l) (e : Datum s (C.momentRight D f)) :
    UnitDerivative (fun z ↦ (t.vacuum (k z) * s.vacuum (l z) * e.action (l z)) ^ 2)
      (tr (ad p) (central C (C.momentLeft D f))) := by
  have he : UnitDerivative (fun z ↦ e.action (l z) ^ 2)
      (tr (ad q) (central D (C.momentRight D f))) :=
    ⟨by rw [hl.origin,e.action_one,one_pow],e.square q m.second l hl⟩
  have ht : vacuumTwice C D p q + tr (ad q) (central D (C.momentRight D f)) =
      tr (ad p) (central C (C.momentLeft D f)) := by
    rw [m.vacuum hd,← m.lemma_8_22 hd hf hx hy h]
    abel
  simpa only [mul_pow,ht] using (hv.derivative m hk hl).mul he

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
