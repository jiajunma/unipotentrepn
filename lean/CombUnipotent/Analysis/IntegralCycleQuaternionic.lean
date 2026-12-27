import CombUnipotent.Analysis.IntegralCycleOrdinary

/-! # The equality step in §10 for the quaternionic types -/

noncomputable section
namespace BMSZ.Analysis.IntegralCycle
open BMSZ.Orbit BMSZ.Orbit.SYD
open scoped Classical

variable {s : Kind} {xs : DualPart} {q p : Signs} {n : ℕ} {src : List SYD}

def starForms (s : Kind) (k : ℕ) : Finset Signs :=
  if s = .Cstar then signatures s k else {eqPair (k/2)}

def starStep (s : Kind) (p : Signs) (E : SYD) : List SYD :=
  if base E ≤ p ∧ RowOK s (p - base E) then [(p - base E) :: E] else []

theorem starStep_image (s : Kind) (p : Signs) (E : SYD) (w : SYD → Cycle) :
    image w (starStep s p E) = viaNaive s E p w := by
  unfold starStep viaNaive
  split <;> simp

def starNext (s : Kind) (xs : DualPart) (q : Signs) (n : ℕ) :=
  starStep s.dual (q + eqPair (kappa s xs.sum n))

def starPredicted (s : Kind) (src : List SYD) (p : Signs) : List SYD :=
  src.flatMap (starStep s p)

def StarSource (s : Kind) (xs : DualPart) (q : Signs) (n : ℕ) (src : List SYD) : Prop :=
  ∀ E ∈ src, Situation s xs E ∧ sig E = q ∧ (cols E).sum = n

theorem starForms_size (hn : xs.sum % 2 = 0) (hp : p ∈ starForms s xs.sum) :
    p.1 + p.2 = xs.sum := by
  unfold starForms at hp
  split at hp
  · exact (mem_signatures.mp hp).1
  · rw [Finset.mem_singleton] at hp
    rw [hp]
    simp only [eqPair]
    omega

theorem starNext_ne (hq : quaternionic s) (h : StarSource s xs q n src)
    (hp : p.1 + p.2 = xs.sum) (Y : SYD) (hy : Y ∈ starPredicted s src p) :
    starNext s xs q n Y ≠ [] := by
  obtain ⟨E,hE,hY⟩ := List.mem_flatMap.mp hy
  obtain ⟨h₀,rfl,rfl⟩ := h E hE
  unfold starStep at hY
  split at hY
  · rename_i he
    obtain rfl := List.mem_singleton.mp hY
    have hb := (lemma_10_4_quaternionic h₀ hq hp he.1).2
    intro hz
    apply hb
    rw [← starStep_image]
    exact (congrArg (image basis) hz).trans (image_nil basis)
  · simp at hY

theorem star_total (hq : quaternionic s) (hn : xs.sum % 2 = 0)
    (h : StarSource s xs q n src) :
    ∑ p ∈ starForms s xs.sum, image basis ((starPredicted s src p).flatMap (starNext s xs q n)) =
      inductionMap s.dual (kappa s xs.sum n) (image basis src) := by
  simp only [starPredicted,List.flatMap_assoc]
  rw [← one_smul ℤ (inductionMap _ _ _)]
  apply expand _ _ _ _ id
  intro X hX
  obtain ⟨hx,rfl,rfl⟩ := h X hX
  simp only [image_flat,starNext,starStep_image,one_smul,id_eq]
  cases s <;> simp [quaternionic] at hq
  · exact prop_10_5_d hx hn
  · rw [starForms,ite_eq_right (by decide),Finset.sum_singleton]
    exact prop_10_5_c hx hn

/-- The $k-2$ quotient in type C* contributes zero on the top orbit,
so the induced weak equality has the same form in both cases. -/
theorem quaternionic_equality (hq : quaternionic s) (hn : xs.sum % 2 = 0)
    (h : StarSource s xs q n src) (first actual : Signs → List SYD)
    (h₁ : ∀ p ∈ starForms s xs.sum, (first p).Subperm (starPredicted s src p))
    (h₂ : ∀ p ∈ starForms s xs.sum,
      (actual p).Subperm ((first p).flatMap (starNext s xs q n)))
    (ht : (∑ p ∈ starForms s xs.sum, image basis (actual p)) =
      inductionMap s.dual (kappa s xs.sum n) (image basis src)) :
    ∀ p ∈ starForms s xs.sum, (first p).Perm (starPredicted s src p) ∧
      (actual p).Perm ((starPredicted s src p).flatMap (starNext s xs q n)) :=
  two_steps _ (fun _ ↦ starNext s xs q n) basis (fun x ↦ by simp)
    _ _ _ h₁ h₂ (fun _ hp ↦ starNext_ne hq h (starForms_size hn hp))
    (ht.trans (star_total hq hn h).symm)

end BMSZ.Analysis.IntegralCycle
