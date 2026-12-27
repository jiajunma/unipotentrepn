import CombUnipotent.Analysis.SharpBlockGram

/-! # Cartan coordinates of the first embedded group in the doubling construction -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical


open Weights ActualExtension Symplectic

theorem embed_moments {n m : ℕ} (h : n ≤ m) (t : Coord n) (c z w k : ℕ) :
    moments c w (embed h t) k - ((2*c*m+w : ℕ) : ℝ) =
    moments c z t k - ((2*c*n+z : ℕ) : ℝ) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [embed_pad,← moments_abs c z t]
  let f (x : ℝ) := exp (2*x)^k
  have h₀ : f 0 = 1 := by simp [f]
  unfold moments
  rw [sum_axes c w _ f,sum_axes c z _ f,Fin.sum_univ_add]
  simp [pad,unsigned,h₀]
  ring

theorem ambient_moments {A U R : Signature} (a : Ambient A U R) (t : Coord A.rank) (k : ℕ) :
    moments R.copies R.zeroWeights (embed a.rank t) k =
    moments A.copies A.zeroWeights t k + U.dim := by
  have hc : R.copies = A.copies := by
    exact_mod_cast (show (R.copies:ℝ) = A.copies by rw [R.copies_eq,A.copies_eq,a.mult])
  have he := embed_moments a.rank t R.copies A.zeroWeights R.zeroWeights k
  rw [weights_dim R,hc,weights_dim A,a.dim,Nat.cast_add] at he
  rw [hc]
  linarith

open SectionTen.InductionStep
theorem coord_moments (S : ClassicalGroup) (g : S.G) (k : ℕ) :
    (LinearMap.trace ℂ S.V ((S.space.polarGram (S.native.defining.data.rep g)).val.toLinearMap ^ k)).re =
    moments S.sig.copies S.sig.zeroWeights (S.native.coord g) k :=
  (S.matrix.coord_singular S.sig S.native.matched.fits (S.native.cover.proj g)).moments k

variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)

theorem coord_embed (x : A.G) : R.native.coord (d.j x) =
    embed d.signature.rank (A.native.coord x) := by
  have hr := R.matrix.coord_ordered R.sig R.native.matched.fits (R.native.cover.proj (d.j x))
  change Antitone (R.native.coord (d.j x)) ∧ (∀ i, 0 ≤ R.native.coord (d.j x) i) at hr
  have ht := A.matrix.coord_chamber A.sig A.native.matched.fits (A.native.cover.proj x)
  have hp (i : Fin R.sig.rank) : 0 ≤ embed d.signature.rank (A.native.coord x) i := by
    unfold embed ActualExtension.extend unsigned
    split <;> simp
  apply moments_injective (c := R.sig.copies) (z := R.sig.zeroWeights)
    (by rcases R.sig.copies_cases with h|h <;> omega) hr.1 _ hr.2 hp
  · funext k
    have he := d.diagonal x 1
    rw [map_one,mul_one,map_one] at he
    rw [ambient_moments d.signature,← coord_moments,← coord_moments]
    exact gram_trace d.space he k
  · intro i j hij
    rcases hij.eq_or_lt with h|h
    · rw [h]
    · exact (le_abs_self _).trans ((d.signature.chamber ht).1 i j h)

end BMSZ.Analysis.Sharp
