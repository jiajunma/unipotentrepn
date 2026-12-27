import CombUnipotent.Analysis.IntegralCycle

/-! # The equality step in §10 for the four ordinary types -/

noncomputable section
namespace BMSZ.Analysis.IntegralCycle
open BMSZ.Orbit BMSZ.Orbit.SYD

variable {ι α β : Type*}

/-- Expand the weak prediction one source label at a time. -/
theorem expand (s : Finset ι) (src : List α) (f : ι → α → List β) (w : β → Cycle)
    (e : α → SYD) (k : ℕ) (s₀ : Kind) (m : ℤ)
    (h : ∀ x ∈ src, (∑ i ∈ s, image w (f i x)) = m • induced s₀ k (e x)) :
    ∑ i ∈ s, image w (src.flatMap (f i)) =
      m • inductionMap s₀ k (image (basis ∘ e) src) := by
  induction src with
  | nil => simp
  | cons x xs ih =>
    have he := h x List.mem_cons_self
    have ht := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    simp only [List.flatMap_cons,image_append,Finset.sum_add_distrib,he,ht,image_cons,
      Function.comp_apply,map_add,inductionMap_basis,smul_add]

variable {γ : RootType} {xs : DualPart} {q : Signs} {n : ℕ} {src : List ILS}

/-- Each occurrence is counted, including repeated irreducibles. -/
def OverSource (γ : RootType) (xs : DualPart) (q : Signs) (n : ℕ) (src : List ILS) : Prop :=
  ∀ X ∈ src, Situation (ordinary γ) xs X.unmark ∧ sig X.unmark = q ∧
    (cols X.unmark).sum = n

def predicted (γ : RootType) (src : List ILS) (p : Signs) :=
  src.flatMap fun X ↦ runLift X γ p

def next (γ : RootType) (xs : DualPart) (q : Signs) (n : ℕ) (Y : ILS) :=
  runLift Y γ.dualDescent (q + eqPair (kappa (ordinary γ) xs.sum n))

theorem next_ne (h : OverSource γ xs q n src) {p : Signs} (hp : p.1 + p.2 = xs.sum)
    (hb : oddFree (ordinary γ) = false → p.1 = p.2)
    (Y : ILS) (hY : Y ∈ predicted γ src p) : next γ xs q n Y ≠ [] := by
  obtain ⟨X,hX,hy⟩ := List.mem_flatMap.mp hY
  obtain ⟨hx,rfl,rfl⟩ := h X hX
  exact lemma_10_4_term hx hp hb hy

theorem weak_positive (Y : ILS) : 0 < degree (weak Y) := by simp [weak]

theorem twice_eq (γ : RootType) (p q : Signs) (X : ILS) :
    image weak ((runLift X γ p).flatMap fun y ↦ runLift y γ.dualDescent q) =
      twice X γ p q := by
  rw [image_flat]
  rfl

theorem next_eq (γ : RootType) (p q : Signs) (n : ℕ) (xs : DualPart) (X : ILS) :
    image weak ((runLift X γ p).flatMap (next γ xs q n)) =
      twice X γ p (q + eqPair (kappa (ordinary γ) xs.sum n)) := twice_eq ..

/-- In B and D the two induced summands give total coefficient two.
The comparison then gives equality for each real form individually. -/
theorem orthogonal (ho : oddFree (ordinary γ)) (h : OverSource γ xs q n src)
    (first actual : Signs → List ILS)
    (h₁ : ∀ p ∈ signatures (ordinary γ) xs.sum, (first p).Subperm (predicted γ src p))
    (h₂ : ∀ p ∈ signatures (ordinary γ) xs.sum,
      (actual p).Subperm ((first p).flatMap (next γ xs q n)))
    (ht : (∑ p ∈ signatures (ordinary γ) xs.sum, image weak (actual p)) =
      (2 : ℤ) • inductionMap (ordinary γ).dual (kappa (ordinary γ) xs.sum n) (image weak src)) :
    ∀ p ∈ signatures (ordinary γ) xs.sum, (first p).Perm (predicted γ src p) ∧
      (actual p).Perm ((predicted γ src p).flatMap (next γ xs q n)) := by
  apply two_steps _ (fun _ ↦ next γ xs q n) weak weak_positive _ _ _ h₁ h₂
  · exact fun p hp ↦ next_ne h (mem_signatures.mp hp).1 (by simp [ho])
  · refine ht.trans (Eq.symm ?_)
    simp only [predicted,List.flatMap_assoc]
    apply expand _ _ _ _ ILS.unmark
    intro X hX
    obtain ⟨hx,rfl,rfl⟩ := h X hX
    simp only [next_eq]
    exact prop_10_5_a ho hx

def twist (X : ILS) (b : Bool) : ILS := if b then X.twistBD (-1) (-1) else X

def predictedPair (γ : RootType) (src : List ILS) (xs : DualPart) (b : Bool) :=
  src.flatMap fun X ↦ runLift (twist X b) γ (eqPair (xs.sum/2))

/-- In C and M the two copies are the original input and its determinant
twist. Twisting the final label does not change its weak cycle. -/
theorem symplectic (ho : oddFree (ordinary γ) = false) (hn : xs.sum % 2 = 0)
    (h : OverSource γ xs q n src) (first actual : Bool → List ILS)
    (h₁ : ∀ b, (first b).Subperm (predictedPair γ src xs b))
    (h₂ : ∀ b, (actual b).Subperm ((first b).flatMap (next γ xs q n)))
    (ht : ∑ b, image weak (actual b) =
      inductionMap (ordinary γ).dual (kappa (ordinary γ) xs.sum n) (image weak src)) :
    ∀ b, (first b).Perm (predictedPair γ src xs b) ∧
      (actual b).Perm ((predictedPair γ src xs b).flatMap (next γ xs q n)) := by
  suffices ∀ b ∈ Finset.univ, (first b).Perm (predictedPair γ src xs b) ∧
      (actual b).Perm ((predictedPair γ src xs b).flatMap (next γ xs q n)) from
    fun b ↦ this b (Finset.mem_univ b)
  apply two_steps _ (fun _ ↦ next γ xs q n) weak weak_positive _ _ _
    (fun b _ ↦ h₁ b) (fun b _ ↦ h₂ b)
  · intro b _ y hy
    obtain ⟨X,hX,hY⟩ := List.mem_flatMap.mp hy
    have he : (twist X b).unmark = X.unmark := by cases b <;> simp [twist]
    obtain ⟨hx,hq,hs⟩ := h X hX
    unfold next
    rw [← hq,← hs,← he]
    exact lemma_10_4_term (by rwa [he]) (by simp only [eqPair]; omega) (fun _ ↦ rfl) hY
  · refine ht.trans (Eq.symm ?_)
    simp only [predictedPair,List.flatMap_assoc]
    rw [← one_smul ℤ (inductionMap _ _ _)]
    apply expand _ _ _ _ ILS.unmark
    intro X hX
    obtain ⟨hx,rfl,rfl⟩ := h X hX
    simp only [next_eq,Fintype.sum_bool,one_smul]
    rw [add_comm]
    exact prop_10_5_b ho hx

end BMSZ.Analysis.IntegralCycle
