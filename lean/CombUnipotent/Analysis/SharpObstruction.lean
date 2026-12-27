import CombUnipotent.Analysis.SharpThin

/-! # Necessary margins from translations along the two axes and the diagonal -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

variable {a b D E : ℝ} {S T : Signature}
open scoped ENNReal

def Finite (S T : Signature) (a b D E : ℝ) :=
  (∫⁻ z : Pair S T, ENNReal.ofReal (kernel S T a b D E z) ∂(volume.prod volume)) ≠ ∞

/-- Finiteness even on an arbitrarily thin strip at the first ray. -/
def Narrow (S T : Signature) (a b D E ε : ℝ) :=
  (∫⁻ z : Pair S T, ENNReal.ofReal
    ((strip S ε ×ˢ strip T ε).indicator (kernel S T a b D E) z) ∂(volume.prod volume)) ≠ ∞

theorem Finite.narrow (h : Finite S T a b D E) (ε : ℝ) : Narrow S T a b D E ε := by
  refine ne_top_of_le_ne_top h (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_)
  exact Set.indicator_le_self' (fun _ _ ↦ kernel_nonneg _ _ _ _ _ _ _) _

variable {ε : ℝ}

theorem strict_rate (h : Narrow S T a b D E ε) (hb : 0 ≤ b)
    {u : Pair S T} (hu : u ∈ ordered S ×ˢ ordered T) (hz : moment u.1 = 0 ∧ moment u.2 = 0)
    {p : Pair S T} (hp : p ∈ thin S ε ×ˢ thin T ε)
    (he : p-u ∉ ordered S ×ˢ ordered T) : logRate S T a b D E u < 0 := by
  by_contra! hn
  let f := (strip S ε ×ˢ strip T ε).indicator (kernel S T a b D E)
  have hf : Measurable f := (kernel_measurable _ _ _ _ _ _).indicator
    ((strip_open S ε).prod (strip_open T ε)).measurableSet
  have hp₀ (x) (hx : x ∈ thin S ε ×ˢ thin T ε) : 0 < f x := by
    rw [show f x = _ from Set.indicator_of_mem (show x ∈ strip S ε ×ˢ strip T ε from
      ⟨hx.1.2,hx.2.2⟩) (kernel S T a b D E)]
    exact kernel_pos ⟨hx.1.1,hx.2.1⟩
  have hz₀ (x) (hx : x ∉ ordered S ×ˢ ordered T) : f x = 0 := by
    simp [f,Set.indicator,kernel_zero hx]
  refine h (cone hf u ((ordered_closed S).prod (ordered_closed T))
    ((thin_open S ε).prod (thin_open T ε)) hz₀ hp₀ ?_ hp he)
  intro x
  have h₀ : 0 ≤ f (x+u) := Set.indicator_nonneg (fun _ _ ↦ kernel_nonneg _ _ _ _ _ _ _) _
  by_cases hx : x ∈ ordered S ×ˢ ordered T
  · by_cases ht : x ∈ strip S ε ×ˢ strip T ε
    · have h' : x+u ∈ strip S ε ×ˢ strip T ε := by
        change moment (x.1+u.1) < ε ∧ moment (x.2+u.2) < ε
        rw [moment_add hx.1 hu.1,moment_add hx.2 hu.2,hz.1,hz.2,add_zero,add_zero]
        exact ht
      rw [Set.indicator_of_mem ht,Set.indicator_of_mem h']
      exact kernel_shift hu hb hn x
    exact le_trans (Set.indicator_of_notMem ht _).le h₀
  exact (hz₀ _ hx).le.trans h₀

theorem strict_axes (hε : 0 < ε) (h : Narrow S T a b D E ε) (hb : 0 ≤ b)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 < c ∨ 0 < d)
    (hs : S.rank = 0 → c = 0) (ht : T.rank = 0 → d = 0) :
    b * min c d < a * E * c + a * D * d := by
  let u : Pair S T := (axis S c,axis T d)
  have hu : u ∈ ordered S ×ˢ ordered T := ⟨axis_ordered _ hc,axis_ordered _ hd⟩
  have hn : logRate S T a b D E u < 0 := by
    rcases he with h₁|h₂
    · obtain ⟨x,hx,hx'⟩ := escapes S hε h₁ (Nat.pos_of_ne_zero (fun h ↦ h₁.ne' (hs h)))
      obtain ⟨y,hy,_⟩ := thin_small T hε zero_lt_one
      exact strict_rate h hb hu ⟨moment_axis _ _,moment_axis _ _⟩ (p := (x,y)) ⟨hx,hy⟩ (fun h ↦ hx' h.1)
    · obtain ⟨x,hx,_⟩ := thin_small S hε zero_lt_one
      obtain ⟨y,hy,hy'⟩ := escapes T hε h₂ (Nat.pos_of_ne_zero (fun h ↦ h₂.ne' (ht h)))
      exact strict_rate h hb hu ⟨moment_axis _ _,moment_axis _ _⟩ (p := (x,y)) ⟨hx,hy⟩ (fun h ↦ hy' h.2)
  simp only [logRate,u,mass_axis S hc hs,mass_axis T hd ht,moment_axis] at hn
  linarith [mul_le_mul_of_nonneg_left (mixed_axis S T hc hd hs ht) hb]

end BMSZ.Analysis.Sharp
