import CombUnipotent.CountingProof.OddChain

/-! # Replacing a local window, including its left and right neighbours -/

namespace DualPart.OddSwap

variable {p q p' q' : ℕ → ℕ} {k X Y : ℕ}

/-- All columns other than the exchanged pair keep their heights. -/
structure Fixed (p q p' q' : ℕ → ℕ) (k : ℕ) : Prop where
  left : ∀ j, j ≠ k+1 → p' j = p j
  right : ∀ j, j ≠ k → q' j = q j

theorem Fixed.symm (h : Fixed p q p' q' k) : Fixed p' q' p q k :=
  ⟨fun j hj ↦ (h.left j hj).symm,fun j hj ↦ (h.right j hj).symm⟩

/-- Source selected, target unselected. -/
structure Exchange (p q p' q' : ℕ → ℕ) (k X Y : ℕ) : Prop extends Fixed p q p' q' k where
  lt : Y < X
  srcP : p (k+1) = X+1
  srcQ : q k = Y
  dstP : p' (k+1) = Y+1
  dstQ : q' k = X
  prev : ∀ j, k = j+1 → X ≤ q j
  afterP : p (k+2) ≤ Y+1
  afterQ : q (k+1) ≤ Y

namespace Chain
variable {A : Chain} {W : Window}

def window (A : Chain) (k : ℕ) : Window :=
  ⟨A.t k,A.r k,A.c k,⟨A.t (k+1),A.r (k+1),A.c (k+1),A.r (k+2)⟩⟩

def edge (A : Chain) (q : ℕ → ℕ) (k : ℕ) : Edge :=
  ⟨q (k+1),A.t (k+2),A.c (k+2)⟩

def patch (A : Chain) (k : ℕ) (W : Window) : Chain where
  t j := if j = k then W.t else if j = k+1 then W.inner.t else A.t j
  r j := if j = k then W.r else if j = k+1 then W.inner.r else
    if j = k+2 then W.inner.nextR else A.r j
  c j := if j = k then W.c else if j = k+1 then W.inner.c else A.c j

@[simp] theorem window_patch : (A.patch k W).window k = W := by
  simp [window,patch]

theorem edge_patch (h : Fixed p q p' q' k) :
    (A.patch k W).edge q' k = A.edge q k := by
  simp [edge,patch,h.right (k+1) (by omega)]

@[simp] theorem patch_patch {U : Window} :
    (A.patch k W).patch k U = A.patch k U := by
  apply Chain.ext <;> funext i <;> simp only [patch] <;> split_ifs <;> rfl

@[simp] theorem patch_window : A.patch k (A.window k) = A := by
  apply Chain.ext <;> funext i <;> simp only [patch,window] <;> split_ifs <;> first | rfl | (subst i; rfl)

theorem fits_window (h : A.Valid p q) {a b : ℕ} (hp : p (k+1) = b+1) (hq : q k = a) :
    (A.window k).Fits (A.edge q k) (p k) a b := by
  have := Valid.col h k
  have := Valid.col h (k+1)
  have := Valid.col h (k+2)
  have := Valid.next h k
  have := Valid.next h (k+1)
  rw [show k+1+1 = k+2 by rfl] at this
  simp only [window,edge,Window.Fits,Window.Head,Inner.Fits]
  omega

theorem edge_small (h : A.Valid p q) (hp : p (k+2) ≤ Y+1) (hq : q (k+1) ≤ Y) :
    (A.edge q k).Small Y := by
  have := Valid.col h (k+2)
  have := Valid.next h (k+1)
  rw [show k+1+1 = k+2 by rfl] at this
  simp only [edge,Edge.Small]
  omega

theorem patch_bound {m : ℕ} (hw : W.SameHead X (A.window k)) (ha : A.t 0 ≤ m)
    (hx : k = 0 → X ≤ m) : (A.patch k W).t 0 ≤ m := by
  have ht := hw.1
  by_cases hk : k = 0
  · subst k
    simp only [patch,window,ite_true] at ht ⊢
    have := hx rfl
    omega
  · simpa [patch,Ne.symm hk] using ha

theorem patch_valid (h : A.Valid p q) (f : Fixed p q p' q' k) {m : ℕ}
    (hp : p' (k+1) = m+1) (hl : ∀ j, k = j+1 → X ≤ q j)
    (hw : W.SameHead X (A.window k)) (hv : W.Fits (A.edge q k) (p k) (q' k) m) :
    (A.patch k W).Valid p' q' := by
  simp only [Window.SameHead,window] at hw
  simp only [Window.Fits,Window.Head,Inner.Fits,edge] at hv
  constructor
  · intro i
    have ha := Valid.col h i
    simp only [cuts,patch]
    by_cases h0 : i = k
    · subst i; rw [f.left k (by omega)]
      simp only [↓reduceIte]; omega
    rw [f.right i h0]
    by_cases h1 : i = k+1
    · subst i; simp only [h0,↓reduceIte]; omega
    rw [f.left i h1]
    by_cases h2 : i = k+2
    · subst i; simp only [h0,h1,↓reduceIte]; omega
    · simp only [h0,h1,h2,↓reduceIte]; exact ha
  · intro i
    have ha := Valid.next h i
    simp only [cuts,patch]
    by_cases h0 : i = k
    · subst i; simp; omega
    rw [f.right i h0]
    by_cases h1 : i = k+1
    · subst i; simp [show k+1+1 = k+2 by rfl]; exact ⟨ha.1,by omega⟩
    by_cases hb : i+1 = k
    · have hh := hl i hb.symm
      have := Valid.col h i
      simp only [h0,h1,hb,↓reduceIte]
      rw [← hb] at hw
      omega
    simp only [h0,h1,hb,show i+1 ≠ k+1 by omega,show i+1 ≠ k+2 by omega,↓reduceIte]
    exact ha

end Chain
end DualPart.OddSwap
