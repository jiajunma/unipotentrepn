import CombUnipotent.MYD.MixedACRows
import CombUnipotent.Construction.Parameters

/-!
# Four labels with the same multiplicity-one weak associated cycle

The only use of the GL parameter is through Counting Theorem 2.12. The argument
applies unchanged to the two genuine extensions in the metaplectic case.
-/

namespace BMSZ.Construction.MixedAC.Family
open DualPart Orbit Counting Orbit.SYD MarkedCount

variable {f : Family} {n : ℕ}

theorem permitted (h : f.Valid n) : Permitted f.kind n (f.source n) := by
  have hn := h.1
  cases f <;>
    refine ⟨?_,by omega,?_,?_⟩ <;>
    simp [Typed,RowOK,source,rows,kind,Analysis.Kind.dual,oddFree,quaternionic]

private theorem splits_zero (s : Analysis.Kind) : splits s 0 (0,0) = {(0,0)} := by
  ext ⟨p,q⟩
  simp [mem_splits,bothEven]
  grind

/-- Here κ = c₁, hence δ₀ = 0. Both (9.36) and (9.37) give a single shift. -/
theorem weak_image (f : Family) (n : ℕ) :
    inductionMap f.kind n (basis (f.source n)) = basis (f.target n) := by
  have hr : rows (f.source n) = n := by cases f <;> simp [source,rows]
  have hc : choices f.kind n (f.source n) = {(0,0)} := by
    simp [choices,hr,eqPair,splits_zero]
  have ht : term f.kind n (f.source n) (0,0) = f.target n := by
    cases f <;> simp [term,changeRows,Change.apply,source,target,rows,eqPair]
  rw [inductionMap_basis, induced, hc, Finset.sum_singleton, ht, hr]
  simp [SYD.multiplicity,basis]

/-- The signed orbit has only one positive nonzero multiplicity coordinate at
a free length. This accounts for the two determinant characters of O(n). -/
def Lines (f : Family) (E : SYD) :=
  ↥(Above (root f.kind) (cols E) (sig E) E)

theorem source_card (h : f.Valid n) : Nat.card (f.Lines (f.source n)) = 2 := by
  have hn : n ≠ 0 := by have := h.1; omega
  have ho : ordinary (root f.kind) = f.kind := by cases f <;> rfl
  have ha : f.source n ∈ signedAt (root f.kind) (cols (f.source n)) (sig (f.source n)) :=
    mem_signedAt.mpr ⟨by rw [ho]; exact (permitted h).typed,rfl,rfl⟩
  unfold Lines
  rw [card_above ha]
  have he (γ : RootType) : bits γ [] = 0 := by simp [bits]
  cases f <;> simp [source,kind,root,bits_cons,rowBits,constrained,RootType.dualDescent,he,hn]

theorem target_card (h : f.Valid n) : Nat.card (f.Lines (f.target n)) = 2 := by
  have ho : ordinary (root f.kind) = f.kind := by cases f <;> rfl
  have ht : Typed f.kind (f.target n) := by
    rw [target]
    exact ⟨ok_zero _,ok_zero _,by rw [dual_dual]; exact (permitted h).typed⟩
  have ha : f.target n ∈ signedAt (root f.kind) (cols (f.target n)) (sig (f.target n)) :=
    mem_signedAt.mpr ⟨by rw [ho]; exact ht,rfl,rfl⟩
  unfold Lines
  rw [card_above ha]
  have hn : n ≠ 0 := by have := h.1; omega
  have he (γ : RootType) : bits γ [] = 0 := by simp [bits]
  cases f <;>
    simp [target,source,kind,root,bits_cons,rowBits,constrained,RootType.dualDescent,he,hn]

theorem gl_card (h : f.Valid n) : Nat.card (Bad.PAP (badDiagram (orbit h)) f.kind) = 2 := by
  have hf : Bad.free f.kind = true := by cases f <;> rfl
  refine (Bad.card_GL (orbit h).gl_sorted (Bad.valid_gl (orbit h))).trans ?_
  rw [Bad.glCount,hf,ite_eq_left rfl]
  change (∏ i ∈ Finset.range (first (bad _ _)), ((bad _ _).count (i+1) + 1)) = _
  rw [(parts h).2]
  have hn := h.1
  rw [show first [n] = n by rfl,Finset.prod_eq_single_of_mem (n-1)
    (Finset.mem_range.mpr (by omega))]
  · simp [show n-1+1 = n by omega]
  · intro i _ hi
    simp [show n ≠ i+1 by omega]

def Inputs (h : f.Valid n) :=
  Bad.PAP (badDiagram (orbit h)) f.kind × f.Lines (f.source n)

theorem four (h : f.Valid n) : Nat.card (Inputs h) = 4 := by
  rw [Inputs,Nat.card_prod,gl_card h,source_card h]

/-- Any proposed marked output over the specified orbit must have a collision.
The proof does not choose or conjecture a rule for the resulting line. -/
theorem collision (h : f.Valid n) (g : Inputs h → f.Lines (f.target n)) :
    ¬ Function.Injective g := by
  intro hi
  have : Finite (f.Lines (f.target n)) :=
    Nat.finite_of_card_ne_zero (by rw [target_card h]; decide)
  have hc := Nat.card_le_card_of_injective g hi
  rw [four h,target_card h] at hc
  omega


/-- Transfer to any packet with the paper's representation-theoretic inputs.
The first map realizes the two residual lines by Theorem 5.3(b). The second
is normalized induction with the bad representation indexed by a PAP. The
last input states only that rank one over this orbit is a line character. -/
theorem packet_collision {U P A : Type*} (h : f.Valid n)
    (realize : f.Lines (f.source n) → U) (hi : Function.Injective realize)
    (ind : Bad.PAP (badDiagram (orbit h)) f.kind × U → P)
    (hj : Function.Injective ind)
    (weak : U → Cycle) (hw : ∀ x, weak (realize x) = basis (f.source n))
    (ac : P → A) (forget : A → Cycle)
    (hind : ∀ b u, forget (ac (ind (b,u))) = inductionMap f.kind n (weak u))
    (line : f.Lines (f.target n) → A)
    (hl : ∀ p, forget (ac p) = basis (f.target n) → ac p ∈ Set.range line) :
    ¬ Function.Injective ac := by
  let g : Inputs h → P := fun t ↦ ind (t.1,realize t.2)
  have hg : Function.Injective g := by
    intro x y he
    obtain ⟨hb,hu⟩ := Prod.mk.inj (hj he)
    exact Prod.ext hb (hi hu)
  have hs : ∀ t, ∃ a, line a = ac (g t) := by
    intro t
    apply hl
    dsimp [g]
    rw [hind,hw,weak_image]
  choose a ha using hs
  intro hinj
  apply collision h a
  intro x y he
  exact hg (hinj ((ha x).symm.trans ((congrArg line he).trans (ha y))))

end BMSZ.Construction.MixedAC.Family
