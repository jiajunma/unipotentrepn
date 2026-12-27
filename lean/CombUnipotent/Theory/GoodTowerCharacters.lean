import CombUnipotent.Theory.GoodTowerTwist

/-! # The two determinant operations from actual smooth characters -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

variable {T : Tower} {C : Charts T}

/-- At each group one single pair of quadratic characters. Agreement with
the real form is tested on its maximal compact subgroup. -/
structure Components (C : Charts T) (A : Atlas T) where
  det : ∀ s z, T.G s z →* ℂ
  neg : ∀ s z, T.G s z →* ℂ
  det_sq : ∀ s z g, det s z g * det s z g = 1
  neg_sq : ∀ s z g, neg s z g * neg s z g = 1
  det_closed : ∀ s z, (A s z).Closed (det s z)
  neg_closed : ∀ s z, (A s z).Closed (neg s z)
  pull_det : ∀ {R : Stage} {s z} (u : Position C R s z), OrthogonalSign R →
    ∀ k : R.native.K, det s z (u.group k.val) = R.det k.val
  pull_neg : ∀ {R : Stage} {s z} (u : Position C R s z), OrthogonalSign R →
    ∀ k : R.native.K, neg s z (u.group k.val) = R.negativeDet k

namespace Components
variable {A : Atlas T} (d : Components C A)

theorem determinant {R : Stage} {s z} (u : Position C R s z) (h : OrthogonalSign R) :
    ∀ g, d.det s z (u.group g) = R.det g :=
  compact_quadratic (S := R) (χ := (d.det s z).comp u.group.toMonoidHom) (ψ := (FinalTwist.determinant R).val)
    (fun _ ↦ d.det_sq _ _ _) (FinalTwist.square R) (d.pull_det u h)

def rows : RowCharacters C where
  det s z i := if i = 1 then character A _ (d.det_sq s z) (d.det_closed s z)
    else identity T s z
  neg s z i := if i = 1 then character A _ (d.neg_sq s z) (d.neg_closed s z)
    else identity T s z
  id_det _ _ := rfl
  id_neg _ _ := rfl
  zero_det _ _ := rfl
  zero_neg _ _ := rfl
  pull_det u h := d.determinant u h
  pull_neg u h := d.pull_neg u h
  square := d.neg_sq

end Components

end BMSZ.Theory.GoodTower
