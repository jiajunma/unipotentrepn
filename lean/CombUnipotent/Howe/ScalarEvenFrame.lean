import CombUnipotent.Howe.ScalarGraphBasis

/-! # Orthogonal Witt coordinates for all ordinary dimensions -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

open BMSZ.Theory.GoodIntegral BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open scoped Matrix ComplexConjugate
open Module SiegelGenerator

set_option maxHeartbeats 2600000

/-- Ordinary real graph coordinates in every dimension. -/
def form (m : ℕ) : Form (Fin m) false where
  J := 1
  T := 1
  left := one_mul _
  right := one_mul _
  symmetry := by rw [Matrix.transpose_one]; exact (one_smul ℂ _).symm

theorem transpose (m : ℕ) (X) : (form m).sharp X = Xᵀ := by
  rw [Form.value]
  change (1 : Matrix (Fin m) (Fin m) ℂ) * Xᵀ * 1 = _
  rw [one_mul,mul_one]

/-- Each of the two projected planes will have the unscaled standard metric. -/
def doubleDot (m : ℕ) : LinearMap.BilinForm ℂ (Fin m → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y ↦ 2 * (x ⬝ᵥ y))
    (fun x y z ↦ by rw [add_dotProduct,mul_add])
    (fun c x y ↦ by rw [smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_left_comm])
    (fun x y z ↦ by rw [dotProduct_add,mul_add])
    (fun c x y ↦ by rw [dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_left_comm])

def realSpace (m : ℕ) : ClassicalSpace (Fin m → ℂ) where
  ε := 1
  d := 1
  ε_sq := one_mul _
  d_sq := one_mul _
  B := doubleDot m
  J := (starLinearEquiv ℂ).toLinearMap
  L := LinearMap.id
  B_swap x y := by
    change 2 * (y ⬝ᵥ x) = 1 * (2 * (x ⬝ᵥ y))
    rw [one_mul,dotProduct_comm]
  J_sq x := by
    change star (star x) = ((1:ℂ)*1) • x
    rw [star_star,one_mul,one_smul]
  L_sq x := (one_smul ℂ x).symm
  B_J x y := by
    change 2 * (star x ⬝ᵥ star y) = conj (2 * (x ⬝ᵥ y))
    simp only [dotProduct,map_mul,map_ofNat,map_sum,Pi.star_apply,starRingEnd_apply]
  B_L _ _ := rfl
  comm _ := rfl
  pos x hx := by
    have h := SiegelBasis.positive false x hx
    rw [SiegelBasis.metric] at h
    exact h

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {L : Sections R} {m : ℕ}

/-- Classify the compact adapted form on the specified null plane.
The size of the diagram imposes no parity restriction here. -/
theorem basis (u : F.Coordinates k) (hs : s = .C ∨ s = .M) :
    Nonempty (SiegelWitt.Basis u (form R.sig.p)) := by
  obtain ⟨he,hd⟩ := graph_signs F k (b := false) hs
  have ht : Orbit.Hermitian.Stable R.space.J u.frame.native.X :=
    (SiegelSeed.nativeFrame u.frame.native).stable
  let D := (ClassicalSpace.compact_adapted ht).space
  have he' : (realSpace R.sig.p).ε = D.ε := by
    change (1:ℂ) = R.space.ε * R.space.d
    rw [he,hd,mul_one]
    rfl
  have hd' : (realSpace R.sig.p).d = D.d := rfl
  have hp : D.gradingSignature = (R.sig.p,0) := by
    rw [ClassicalSpace.positive_signature D rfl (fun _ ↦ rfl),plane_rank u]
  have hm : (realSpace R.sig.p).gradingSignature = (R.sig.p,0) := by
    rw [ClassicalSpace.positive_signature _ rfl (fun _ ↦ rfl),finrank_pi,Fintype.card_fin]
  obtain ⟨e,hi⟩ := (Orbit.cartan_classification he' hd').mpr (hm.trans hp.symm)
  refine ⟨hd,e,fun x y ↦ (hi.form x y).trans ?_,fun x y ↦ hi.metric x y⟩
  change 2 * (x ⬝ᵥ y) = 2 * (x ⬝ᵥ (1 : Matrix _ _ ℂ) *ᵥ y)
  rw [Matrix.one_mulVec]

/-- In these coordinates the entries are real along the compact group. -/
theorem real_entry (E : SiegelWitt.Basis u (form m)) (a : R.native.K) (i j : Fin m) :
    conj (E.Z a i j) = E.Z a i j := by
  have he := (E.real a).compatible
  rw [transpose] at he
  exact congrArg (fun t ↦ t j i) he.symm

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
