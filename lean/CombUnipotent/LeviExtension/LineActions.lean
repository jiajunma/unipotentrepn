import CombUnipotent.LeviExtension.LineDetect
import CombUnipotent.LeviExtension.LiftLieRing
import CombUnipotent.LeviExtension.RaisingComposite
import CombUnipotent.LeviExtension.RaisingFirstTwo
import CombUnipotent.LeviExtension.RaisingDifference

/-! # The scaled Lie identities from the local line -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.LocalEvaluation
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module Columns CompactLift

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
  [Module Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  (E : LocalEvaluation M Y)

  {F : ℕ → End ℂ Y}

/-- The bracket acquires exactly one power of the filtration parameter.
Use the Lie equation on the unscaled line at every input degree. -/
theorem line_bracket
    (h : ∀ x y : Y, (∀ n, E.e (F n x) = E.e (F n y)) → x = y)
    (ht : Raises F (fun y ↦ t • y)) (hd : ∀ a, Raises F (E.D a))
    (a b : Q.g) :
    E.D a * E.D b - E.D b * E.D a = scalar Y t * E.D (bracket a b) := by
  let d (x : Q.g) := (E.D x).restrictScalars ℂ
  let u := (scalar Y t).restrictScalars ℂ
  have h₁ (x y) := raising_first_two F (d x) (d y) (hd x) (hd y)
  have h₂ (x) := raising_first_two F u (d x) ht (hd x)
  apply LinearMap.ext
  intro y
  apply h
  intro n
  change E.e (F n (d a (d b y) - d b (d a y))) = E.e (F n (u (d (bracket a b) y)))
  rw [map_sub]
  match n with
  | 0 => rw [(h₁ a b y).1,(h₁ b a y).1,(h₂ _ y).1,sub_zero]
  | 1 => rw [(h₁ a b y).2,(h₁ b a y).2,(h₂ _ y).2,sub_zero]
  | n+2 =>
    rw [raising_composite F (d a) (d b) (hd a) (hd b),
      raising_composite F (d b) (d a) (hd b) (hd a),
      raising_composite F u (d _) ht (hd _)]
    change E.e (E.D a (E.D b (F n y)) - E.D b (E.D a (F n y))) =
      E.e (t • E.D (bracket a b) (F n y))
    rw [map_sub,E.filtration_parameter,E.lie,E.lie,E.lie,E.lie,E.lie,M.lie]
    rfl

/-- The defect of covariance raises degree and vanishes after restriction
to the line, hence vanishes on the full polynomial family. -/
theorem line_covariance
    (h : ∀ x y : Y, (∀ n, E.e (F n x) = E.e (F n y)) → x = y)
    (hk : ∀ k n x, F n (E.ρ k x) = E.ρ k (F n x))
    (hd : ∀ a, Raises F (E.D a))
    (g : G) (a : Q.g) :
    E.D ⟨(s.rep g).conj a.val,Q.conj_mem_g (s.compact g).1 a.prop⟩ *
      E.ρ g = E.ρ g * E.D a := by
  let b : Q.g := ⟨(s.rep g).conj a.val,Q.conj_mem_g (s.compact g).1 a.prop⟩
  let p := (E.D b * E.ρ g).restrictScalars ℂ
  let q := (E.ρ g * E.D a).restrictScalars ℂ
  have hp : Raises F p := by
    change Raises F (fun x ↦ E.D b (E.ρ g x))
    exact ⟨fun x ↦ (hd b).1 _,fun n x ↦ by rw [(hd b).2,hk]⟩
  have hq : Raises F q := by
    change Raises F (fun x ↦ E.ρ g (E.D a x))
    exact ⟨fun x ↦ by rw [hk,(hd a).1,map_zero],fun n x ↦ by rw [hk,(hd a).2]⟩
  have hr := raising_difference F p q hp hq
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  change (p-q) x = 0
  apply h
  intro n
  rw [map_zero,map_zero]
  cases n with
  | zero => rw [hr.1,map_zero]
  | succ n =>
    rw [hr.2]
    change E.e (E.D b (E.ρ g (F n x)) - E.ρ g (E.D a (F n x))) = 0
    rw [map_sub,E.lie,E.compact,E.compact,E.lie,M.cov]
    exact sub_self _

end BMSZ.Theory.LeviExtension.LocalEvaluation
