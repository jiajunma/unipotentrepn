import CombUnipotent.Howe.CenterLines

/-!
# Interpolation on shifted dominant weights

Vary the first part above a bound for the remaining parts. Once this
coordinate is unrestricted, apply induction to the other coordinates.
No separate genericity or noncollision condition is used.
-/

noncomputable section
namespace BMSZ.Howe.CenterTransfer
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.RootDensity Theory Theory.GoodOscillator
open scoped Classical

def Separate (d : ℕ) (f : List ℂ → ℂ) : Prop :=
  ∀ l r : List ℂ, l.length + 1 + r.length = d →
    (fun t ↦ f (l ++ t :: r)) ∈ polynomials

def sample : ℂ → List ℕ → List ℂ
  | _,[] => []
  | a,i :: l => (a + i) :: sample (a-1) l

theorem sample_length (a : ℂ) (l : List ℕ) : (sample a l).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => simp [sample,ih]

theorem Separate.cons {d : ℕ} {f : List ℂ → ℂ} (h : Separate (d+1) f) (c : ℂ) :
    Separate d (fun l ↦ f (c :: l)) := by
  intro l r e
  exact h (c :: l) r (by simp only [List.length_cons];omega)

theorem Separate.tail {d : ℕ} {f : List ℂ → ℂ} (l : List ℂ)
    (h : Separate (d + l.length) f) : Separate d (fun a ↦ f (a ++ l)) := by
  intro a b e
  simpa only [List.append_assoc,List.cons_append] using
    h a (b ++ l) (by rw [List.length_append];omega)

theorem interpolate {d : ℕ} {f g : List ℂ → ℂ} (a : ℂ)
    (hf : Separate d f) (hg : Separate d g)
    (e : ∀ l : List ℕ, l.length = d → l.Pairwise (· ≥ ·) → f (sample a l) = g (sample a l))
    (l : List ℂ) (hl : l.length = d) : f l = g l := by
  induction d generalizing a f g l with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hl]
    exact e [] rfl .nil
  | succ d ih =>
    obtain _|⟨c,l⟩ := l
    · simp at hl
    have he : l.length = d := by simpa using hl
    refine ih (a-1) (hf.cons c) (hg.cons c) ?_ l he
    intro v hv h
    have hlen : ([] : List ℂ).length + 1 + (sample (a-1) v).length = d+1 := by
      rw [sample_length,hv,List.length_nil];omega
    apply congrFun (shifted_eq (hf [] _ hlen) (hg [] _ hlen) (a+v.sum) ?_) c
    intro i
    have hs : ((v.sum+i) :: v).Pairwise (· ≥ ·) :=
      List.pairwise_cons.mpr ⟨fun b hb ↦ le_trans (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) b hb)
        (Nat.le_add_right _ _),h⟩
    simpa only [sample,Nat.cast_add,add_assoc,List.nil_append] using
      e ((v.sum+i) :: v) (by simp [hv]) hs

end BMSZ.Howe.CenterTransfer
