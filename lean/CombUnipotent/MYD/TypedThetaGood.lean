import CombUnipotent.MYD.TypedThetaComparison
import CombUnipotent.Orbit.Matching

/-! # Pointwise comparison on the descended orbit of Section 10.1

The source shape is the actual descended orbit. The result does not
replace the arbitrary defect formulas on all smaller orbits.
-/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open _root_.ILS _root_.ACResult
variable {γ : RootType} {xs : DualPart} {E : ILS}

/-- Defect relative to the naive descent, in the notation of Section 9.5. -/
def defect (xs : DualPart) (E : ILS) : ℕ :=
  (SYD.cols E.unmark).sum - xs.tail.sum

/-- Twice the diagonal coordinate of (9.32). -/
def diagonal (xs : DualPart) : ℤ := first xs - (second xs : ℤ)

/-- Good descent to B or D has defect zero. -/
theorem bd_good (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (h : SYD.Situation (ordinary γ) xs E.unmark) (p q : ℤ) :
    defect xs E = 0 ∧ bd γ p q (defect xs E / 2) = linearTheta γ p q := by
  have ht : orthogonal (ordinary γ) := by rcases ho with rfl|rfl|rfl <;> rfl
  have he : defect xs E = 0 := by rw [defect,h.good.naive (.inl ht),Nat.sub_self]
  exact ⟨he,by rw [he]; exact bd_zero ho p q⟩

/-- The two branches in (9.32) that occur on the descended orbit.
The signature and first-column signature determine which one applies. -/
theorem cm_good_numbers (hm : γ = .C ∨ γ = .M)
    (h : SYD.Situation (ordinary γ) xs E.unmark) :
    let a := (↑(xs.sum/2) : ℤ)-E.sign.1-E.firstColSign.2
    (defect xs E = 0 ∧ 0 ≤ a ∧ diagonal xs = 2*a) ∨
      (defect xs E = 1 ∧ a = -1 ∧ diagonal xs = 0) := by
  have ht : orthogonal (ordinary γ) = false := by rcases hm with rfl|rfl <;> rfl
  have hf : oddFree (ordinary γ) = false := by rw [← SYD.ordinary_orthogonal,ht]
  have hp := h.parity ht
  have h₀ := h.good.le
  have h₁ := h.good.extra
  have hr := h.rows_eq
  have hu := SYD.base_total E.unmark
  have hv := SYD.base_balanced (γ := γ.dualDescent) (by rw [ordinary_dual]; exact h.typed)
    (by rw [ordinary_dual,oddFree_dual,hf]; rfl)
  have hs := sum_split xs
  have hl := second_le_first h.part.sorted
  have he : E.sign.1+E.firstColSign.2 = (SYD.base E.unmark).1 := by
    rw [SYD.unmark_sig,SYD.unmark_fc]
    simp [SYD.base]
  dsimp only [defect,diagonal]
  by_cases hn : (SYD.cols E.unmark).sum = xs.tail.sum
  · left; omega
  · have hy := h.good.balanced hn
    right; omega

theorem cm_good_case (hm : γ = .C ∨ γ = .M)
    (h : SYD.Situation (ordinary γ) xs E.unmark) (j : ℤ) :
    cmCase γ E (xs.sum/2 : ℕ) j =
      cm γ j (defect xs E) (diagonal xs) (generator E) := by
  unfold cmCase
  rcases cm_good_numbers hm h with ⟨hd,ha,hw⟩|⟨hd,ha,hw⟩
  · simp only [hd,hw,ha,↓reduceIte]
  · simp only [hd,hw,ha,↓reduceIte]; norm_num

/-- Equation (9.32) agrees with the implemented lift on the good descended
orbit in the genuine marking convention. -/
theorem cm_good (hm : γ = .C ∨ γ = .M)
    (h : SYD.Situation (ordinary γ) xs E.unmark) (hE : Typed (ordinary γ).dual E) :
    linearTheta γ (xs.sum/2 : ℕ) (xs.sum/2 : ℕ) (generator E) =
      cm γ (γ.cmExponent E.sign) (defect xs E) (diagonal xs) (generator E) := by
  rw [cm_cases hm hE,cm_good_case hm h]

theorem published_M_good (h : SYD.Situation (ordinary .M) xs E.unmark)
    (hE : Typed (ordinary .M).dual E) :
    realize ((E.thetaLiftPublished .M (xs.sum/2 : ℕ) (xs.sum/2 : ℕ)).map (Prod.mk 1)) =
      cm .M ((E.sign.1-E.sign.2-1)/2) (defect xs E) (diagonal xs) (generator E) := by
  rw [published_M hE,cm_good_case (.inr rfl) h]

end BMSZ.Orbit.MYD.Theta
