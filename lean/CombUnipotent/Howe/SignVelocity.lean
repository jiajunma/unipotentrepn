import CombUnipotent.Howe.SignCompact
import CombUnipotent.Howe.BalancedAxes
import CombUnipotent.Howe.FiniteVelocity

/-!
# Differential of a transported compact action

One real compact motion determines the derivative of both polynomial
coefficients. The sign is trivial on that motion. This also allows
different vacuum exponents on the two complex covers.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis Analysis.Polar.Lie Analysis.Symplectic Analysis.RootDensity
open Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Fock.Schrodinger Analysis.StarExact.Decay
open ClassicalSpace ClassicalSpace.PolarOrbit HarishChandra
open Cycle.Stabilizer.SquareRoot PolynomialImage
open ClassicalSpace.PolarOrbit.Infinitesimal

variable {S : ClassicalGroup} {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {m n : ℤ} (d : S.CoverData) (χ : UnitaryCharacter S.G)
  (M : HC (cover S.space S.sig.kind m) X)
  (hs : ClassicalCover (cover S.space S.sig.kind m))
  (ht : ClassicalCover (cover S.space S.sig.kind n))
  (c : RealMatrix (cover S.space S.sig.kind m) (ClassicalLift.compactLift d.standard.line))
  (e : RealMatrix (cover S.space S.sig.kind n) (ClassicalLift.compactLift d.standard.line))
  (hχ : ∀ g, χ.val g * χ.val g = 1)

include hχ in
theorem sign_on_line {p : ℝ → S.G} (hp : ∀ s t, p (s+t) = p s * p t) (t : ℝ) :
    χ.val (p t) = 1 := by
  conv_lhs => rw [← add_halves t,hp,map_mul]
  exact hχ _

include c hs in
theorem compactMotion_on_module (b : real S.space) (hb : S.space.theta b.val = b.val)
    (x : X) (l : Module.Dual ℂ X) :
    HasDerivAt (fun t ↦ l (M.K (ClassicalLift.compactLift d.standard.line
      (compactMotion d b hb t)) x)) (l (M.D (realInclusion S.space b) x)) 0 := by
  let a : S.space.k := ⟨b.val,S.space.mem_k.mpr ⟨b.prop.1,hb⟩⟩
  obtain ⟨L,hL⟩ := MatrixDifferential.coefficient hs (M.reg.coefficient x l)
  have ed : L b.val = l (M.D (realInclusion S.space b) x) := by
    obtain ⟨p,hp,hv⟩ := compact_curve hs a
    have hd : HasDerivAt (fun t : ℝ ↦ l (M.K (p t) x)) (L a.val) 0 :=
      HasDerivAt.comp_ofReal (e := fun z ↦ l (M.K (p z) x))
        (by simpa only [Complex.ofReal_zero] using hL a.val p hp hv)
    exact hd.unique (M.velocity_along hs a p hp.origin hv (curve_entry hp) x l)
  rw [← ed]
  have e' := compactMotion_direction d b hb
  exact MatrixDifferential.real_test hs (M.reg.coefficient x l) hL a
    (p := fun t ↦ ClassicalLift.compactLift d.standard.line (compactMotion d b hb t))
    (by rw [e'.zero,map_one]) (c.vacuum.comp e'.cont).continuousAt (compactMotion_entry d b hb m)

variable {r : ClassicalLift.Points S →* Module.End ℂ X}
  (hr : Rational (cover S.space S.sig.kind n) r)
  (hk : ∀ k, r (ClassicalLift.compactLift d.standard.line k) = signedCompact d χ M k)

include hs ht c e hχ hr hk

theorem signedCompact_test (x : X) (l : Module.Dual ℂ X) {L : Coordinate S.V}
    (hl : ∀ (a : Module.End ℂ S.V) (p : ℂ → ClassicalLift.Points S),
      Curve (cover S.space S.sig.kind n) 0 a p →
      ContinuousAt (fun z ↦ (cover S.space S.sig.kind n).vacuum (p z)) 0 →
      HasDerivAt (fun z ↦ l (r (p z) x)) (L a) 0)
    (b : real S.space) (hb : S.space.theta b.val = b.val) :
    L b.val = l (M.D (realInclusion S.space b) x) := by
  let a : S.space.k := ⟨b.val,S.space.mem_k.mpr ⟨b.prop.1,hb⟩⟩
  have v := compactMotion_direction d b hb
  have hd := MatrixDifferential.real_test ht (hr.coefficient x l) hl a
    (p := fun t ↦ ClassicalLift.compactLift d.standard.line (compactMotion d b hb t))
    (by rw [v.zero,map_one]) (e.vacuum.comp v.cont).continuousAt (compactMotion_entry d b hb n)
  have h (t : ℝ) : χ.val (compactMotion d b hb t).val = 1 :=
    sign_on_line χ hχ (p := fun u ↦ (compactMotion d b hb u).val)
      (fun s t ↦ congrArg Subtype.val (v.add s t)) t
  simp only [hk,signedCompact_apply,h,one_smul] at hd
  exact hd.unique (compactMotion_on_module d M hs c b hb x l)

theorem signedCompact_derivative (a : S.space.k)
    (p : ℂ → ClassicalLift.Points S) (hp : Curve (cover S.space S.sig.kind n) 0 a.val p)
    (hv : ContinuousAt (fun z ↦ (cover S.space S.sig.kind n).vacuum (p z)) 0)
    (x : X) (l : Module.Dual ℂ X) :
    HasDerivAt (fun z ↦ l (r (p z) x))
      (l (M.D ⟨a.val,(S.space.mem_k.mp a.prop).1⟩ x)) 0 := by
  obtain ⟨L,hL⟩ := MatrixDifferential.coefficient ht (hr.coefficient x l)
  have u := signedCompact_test d χ M hs ht c e hχ hr hk x l hL
  suffices L a.val = l (M.D ⟨a.val,(S.space.mem_k.mp a.prop).1⟩ x) by
    rw [← this]
    exact hL _ _ hp hv
  obtain ⟨b,b',hb,hb',eq⟩ := compact_split a
  have eq' : a.val = b.val + Complex.I • b'.val := congrArg Subtype.val eq
  rw [eq,eq',map_add,map_smul,u b hb,u b' hb',map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]

end BMSZ.AC.HC
