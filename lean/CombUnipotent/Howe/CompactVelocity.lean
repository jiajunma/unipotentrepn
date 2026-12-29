import CombUnipotent.Howe.CompactFlow
import CombUnipotent.Howe.SheetVelocity

/-!
# The infinitesimal action on the compact form

Differentiate in real time on the finite cover. Entrywise matrix
velocity transfers the given weak complex derivative to every lift
of the prescribed one-parameter subgroup through one.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q}

open Analysis.Polar.Lie Analysis.OpenCell.Compact NormedSpace
open scoped Matrix.Norms.Operator
attribute [local instance] ClassicalSpace.realTopology
variable [FiniteDimensional ℂ V]

def definingAction (s : Cover G Q) : G →* Module.End ℂ V where
  toFun g := (s.rep g).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g k := by rw [map_mul]; rfl

variable {p : ℝ → s.realCompact} {A : Module.End ℂ V}

def ProjectsTo (p : ℝ → s.realCompact) (A : Module.End ℂ V) : Prop :=
  ∀ t, compactMatrix Q (s.compactProjection (p t)) = exp (t • matrices Q A)

theorem ProjectsTo.derivative (hp : ProjectsTo p A) (u : Coordinate V) :
    HasDerivAt (fun t ↦ u (s.rep (p t).val).toLinearMap) (u A) 0 := by
  have hd : HasDerivAt (fun t ↦ compactMatrix Q (s.compactProjection (p t)))
      (matrices Q A) 0 := by
    unfold ProjectsTo at hp
    simp only [hp]
    simpa only [zero_smul,exp_zero,one_mul] using!
      (hasStrictDerivAt_exp_smul_const (matrices Q A) (0:ℝ)).hasDerivAt
  let B := ((u.restrictScalars ℝ).comp (matrices Q).symm.toLinearMap).toContinuousLinearMap
  have he (x) : B (matrices Q x) = u x := by
    change u ((matrices Q).symm (matrices Q x)) = _
    rw [AlgEquiv.symm_apply_apply]
  have h := B.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  change HasDerivAt (fun t ↦ B (matrices Q (s.rep (p t).val).toLinearMap))
    (B (matrices Q A)) 0 at h
  simpa only [he] using h

theorem ProjectsTo.defining (hp : ProjectsTo p A) :
    velocity ((definingAction s).comp s.realCompact.subtype) p A :=
  fun x l ↦ hp.derivative (l.comp (LinearMap.applyₗ (R := ℂ) x))

variable [TopologicalSpace s.realCompact]

omit [FiniteDimensional ℂ V] in
theorem CompactCoordinates.defining (h : CompactCoordinates s) :
    weakContinuous ((definingAction s).comp s.realCompact.subtype) :=
  fun x l ↦ h.entries (l.comp (LinearMap.applyₗ (R := ℂ) x))

theorem HC.compact_velocity (M : HC s X) (h : ClassicalCover s) (hc : CompactCoordinates s)
    (hp : Direction p) {A : real Q} (ha : Q.theta A.val = A.val)
    (he : ProjectsTo p A.val) :
    velocity (M.K.comp s.realCompact.subtype) p (M.D ⟨A.val,A.prop.1⟩) := by
  let a : Q.k := ⟨A.val,Q.mem_k.mpr ⟨A.prop.1,ha⟩⟩
  obtain ⟨c,hz,hv,hu,hx⟩ := M.diff a
  let d := fun t : ℝ ↦ c (t:ℂ)
  have hd : d 0 = 1 := by simp [d,hz]
  have h₀ : (p 0).val = 1 := by rw [hp.zero]; rfl
  have h₁ : ContinuousAt (fun t ↦ s.vacuum (d t)) 0 := by
    have h' : ContinuousAt (fun z ↦ s.vacuum (c z)) ((0:ℝ):ℂ) := by simpa
    exact h'.comp Complex.continuous_ofReal.continuousAt
  have hm (u : Coordinate V) : SameVelocity (fun t ↦ u (s.rep (d t)).toLinearMap)
      (fun t ↦ u (s.rep (p t).val).toLinearMap) := by
    refine ⟨by simp only [hd,h₀],u a.val,?_,he.derivative u⟩
    exact HasDerivAt.comp_ofReal (e := fun z ↦ u (s.rep (c z)).toLinearMap)
      (by simpa only [Complex.ofReal_zero] using hu u)
  intro x l
  obtain ⟨_,z,hz₁,hz₂⟩ := (M.reg.coefficient x l).same_velocity h hd h₀ h₁
    ((hc.vacuum.comp hp.cont).continuousAt) hm
  have hd' : HasDerivAt (fun t ↦ l (M.K (d t) x)) (l (M.D ⟨A.val,A.prop.1⟩ x)) 0 :=
    HasDerivAt.comp_ofReal (e := fun z ↦ l (M.K (c z) x))
      (by simpa only [Complex.ofReal_zero] using hx x l)
  rw [hz₁.unique hd'] at hz₂
  exact hz₂

end BMSZ.AC
