import CombUnipotent.Theory.JAMSGroup

/-! # The group law on Lie generators and enveloping elements -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem onLie_intertwines {f : Family} {n : ℕ} (g : f.fullGroup n) (x : f.Lie n) :
    (onLie g x).val * g.val.val = g.val.val * x.val := by
  change (g.val.val * x.val * g.val.inv) * g.val.val = g.val.val * x.val
  rw [mul_assoc (g.val.val * x.val) g.val.inv g.val.val, g.val.inv_val, mul_one]

theorem onLie_mul {f : Family} {n : ℕ} (g h : f.fullGroup n) (x : f.Lie n) :
    onLie (g * h) x = onLie g (onLie h x) := by
  apply Subtype.ext
  change g.val.val * h.val.val * x.val * (h.val.inv * g.val.inv) =
    g.val.val * (h.val.val * x.val * h.val.inv) * g.val.inv
  simp only [mul_assoc]

theorem lift_gen {f : Family} {n : ℕ} (g : f.fullGroup n) (x : f.Lie n) :
    liftAction g (ι ℂ x) = ι ℂ (onLie g x) := by
  unfold liftAction
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

theorem lift_one {f : Family} {n : ℕ} :
    liftAction (1 : f.fullGroup n) = AlgHom.id ℂ (f.U n) := by
  apply enveloping_ext
  intro x
  have hx : onLie (1 : f.fullGroup n) x = x := by
    apply Subtype.ext
    change (1 : Mat n) * x.val * 1 = x.val
    rw [one_mul, mul_one]
  unfold liftAction
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  change ι ℂ (onLie (1 : f.fullGroup n) x) = ι ℂ x
  rw [hx]

theorem lift_mul {f : Family} {n : ℕ} (g h : f.fullGroup n) :
    liftAction (g * h) = (liftAction g).comp (liftAction h) := by
  apply enveloping_ext
  intro x
  have ht (s : f.fullGroup n) (x : f.Lie n) :
      liftAction s (ι ℂ x) = ι ℂ (onLie s x) := by
    unfold liftAction
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  rw [AlgHom.comp_apply, ht, ht, ht]
  apply congrArg (fun z => ι ℂ z)
  apply Subtype.ext
  change g.val.val * h.val.val * x.val * (h.val.inv * g.val.inv) =
    g.val.val * (h.val.val * x.val * h.val.inv) * g.val.inv
  simp only [mul_assoc]

theorem isometry_scalars_fix {f : Family} {n : ℕ} (g : f.fullGroup n) {c : ℂ} (hc : g.val.val = c •
    (1 : Mat n)) :
    liftAction g = AlgHom.id ℂ (f.U n) := by
  apply enveloping_ext
  intro x
  have hx : onLie g x = x := by
    apply Subtype.ext
    change g.val.val * x.val * g.val.inv = x.val
    have hcomm : x.val * g.val.val = g.val.val * x.val := by
      rw [hc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    exact (skew_intertwiner_unique (g := (g.val : (Mat n)ˣ)) (x := x) (y := x) hcomm).symm
  change UniversalEnvelopingAlgebra.lift ℂ ((ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n).comp (onLie g)) (ι ℂ x) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  change ι ℂ (onLie g x) = ι ℂ x
  rw [hx]

end BMSZ.Theory.Paper.JAMS.Family
