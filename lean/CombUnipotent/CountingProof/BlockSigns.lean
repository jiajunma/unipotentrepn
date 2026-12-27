import CombUnipotent.CountingProof.SignedPerm
import CombUnipotent.CountingProof.MixedCount

/-!
# The split Cartan parameter in the proof of Counting, Proposition 9.3

The characters on the compact coordinates are encoded by bits. On the
split coordinates we store twice the weight, allowing integral arithmetic
also for the half-integral strings. A signed permutation inverts some split
coordinates. It never changes a character of the two-element group.
-/

noncomputable section
namespace BMSZ.Counting.BlockSigns

variable {I J K : Type*}

/-- The finite data of `δ ⊗ ν` on a split Cartan. -/
structure Param (I : Type*) where
  δ : I → Bool
  twice : I → ℤ

def Param.ν (x : Param I) (i : I) : ℂ := (x.twice i : ℂ) / 2

def Carries (g : SignedPerm I) (x y : Param I) : Prop :=
  ∀ i, y.δ (g.π i) = x.δ i ∧ (y.twice (g.π i) : ℂ) = g.ε i * (x.twice i : ℂ)

theorem carries_iff (g : SignedPerm I) (x y : Param I) :
    Carries g x y ↔ ∀ i, y.δ (g.π i) = x.δ i ∧ y.ν (g.π i) = g.ε i * x.ν i := by
  simp only [Carries, Param.ν, ← mul_div_assoc, div_left_inj₀ (two_ne_zero : (2 : ℂ) ≠ 0)]

/-- Orbit relation for any subgroup of the signed permutations, in particular
the even subgroup for the split special orthogonal group. -/
def orbitRel (W : Subgroup (SignedPerm I)) : Setoid (Param I) where
  r x y := ∃ g ∈ W, Carries g x y
  iseqv := by
    constructor
    · intro x
      exact ⟨1,W.one_mem,fun i ↦ ⟨rfl,by simp⟩⟩
    · rintro x y ⟨g,hg,h⟩
      refine ⟨g⁻¹,W.inv_mem hg,fun i ↦ ?_⟩
      obtain ⟨he,hf⟩ := h (g.π⁻¹ i)
      simp at he hf
      refine ⟨he.symm,?_⟩
      simp [hf, ← mul_assoc, g.sq]
    · rintro x y z ⟨g,hg,h⟩ ⟨f,hf,k⟩
      refine ⟨f*g,W.mul_mem hf hg,fun i ↦ ⟨(k (g.π i)).1.trans (h i).1,?_⟩⟩
      rw [SignedPerm.mul_perm, Equiv.Perm.mul_apply, (k (g.π i)).2, (h i).2,
        SignedPerm.mul_sign, mul_assoc]

def orbit (W : Subgroup (SignedPerm I)) (x : Param I) : Quotient (orbitRel W) :=
  Quotient.mk _ x

theorem orbit_eq {W : Subgroup (SignedPerm I)} {x y : Param I} :
    orbit W x = orbit W y ↔ ∃ g ∈ W, Carries g x y :=
  ⟨Quotient.exact,fun h ↦ @Quotient.sound _ (orbitRel W) x y h⟩

/-- Coordinates of blocks of lengths `n j`. -/
abbrev Coords (n : J → ℕ) := Σ j, Fin (n j)

def weight (n i : ℕ) : ℤ := (n : ℤ) - 1 - 2 * i

/-- Any numbering of the coordinates can be used. In particular all trivial
blocks may come before all sign blocks, as on page 62. -/
def parameter {n : J → ℕ} (σ : J → Bool) (e : Coords n ≃ I) : Param I where
  δ i := σ (e.symm i).1
  twice i := weight (n (e.symm i).1) (e.symm i).2.val

variable {n : J → ℕ} {m : K → ℕ} {σ : J → Bool} {τ : K → Bool}
  {e : Coords n ≃ I} {f : Coords m ≃ I}

@[simp] theorem parameter_δ (t : Coords n) : (parameter σ e).δ (e t) = σ t.1 := by
  simp [parameter]

@[simp] theorem parameter_twice (t : Coords n) :
    (parameter σ e).twice (e t) = weight (n t.1) t.2.val := by
  change (fun r : Coords n ↦ weight (n r.1) r.2.val) (e.symm (e t)) = _
  rw [e.symm_apply_apply]

theorem parameter_ν (j : J) (i : Fin (n j)) :
    (parameter σ e).ν (e ⟨j,i⟩) = ((n j : ℂ) - 1 - 2 * (i.val : ℂ)) / 2 := by
  simp [Param.ν,weight]

/-- Block reordering only needs a pure permutation, even in type D. -/
theorem reorder {W : Subgroup (SignedPerm I)}
    (hw : ∀ p, SignedPerm.permute p ∈ W) (p : J ≃ K)
    (hl : ∀ j, m (p j) = n j) (hs : ∀ j, τ (p j) = σ j) :
    orbit W (parameter σ e) = orbit W (parameter τ f) := by
  let E : Coords n ≃ Coords m := Equiv.sigmaCongr p fun j ↦ finCongr (hl j).symm
  let q := (e.symm.trans E).trans f
  apply orbit_eq.mpr
  refine ⟨SignedPerm.permute q,hw q,?_⟩
  intro i
  obtain ⟨⟨j,r⟩,rfl⟩ := e.surjective i
  have he : q (e ⟨j,r⟩) = f (E ⟨j,r⟩) := by simp [q]
  simp only [SignedPerm.permute_perm, SignedPerm.permute_sign, he, parameter_δ,
    parameter_twice, one_mul]
  change τ (p j) = σ j ∧ (weight (m (p j)) r.val : ℂ) = (weight (n j) r.val : ℂ)
  rw [hs, hl]
  exact ⟨rfl,rfl⟩

/-- Count both signs, including the double occurrence at weight zero. -/
def hits (z : ℤ) (k : ℕ) : ℕ :=
  (if z = (k : ℤ) then 1 else 0) + (if -z = (k : ℤ) then 1 else 0)

theorem hits_neg (z : ℤ) (k : ℕ) : hits (-z) k = hits z k := by
  rw [hits, hits, neg_neg, add_comm]

def mass [Fintype I] (x : Param I) (b : Bool) (k : ℕ) : ℕ :=
  ∑ i, if x.δ i = b then hits (x.twice i) k else 0

theorem mass_orbit [Fintype I] {W : Subgroup (SignedPerm I)} {x y : Param I}
    (h : orbit W x = orbit W y) (b : Bool) (k : ℕ) : mass x b k = mass y b k := by
  obtain ⟨g,_,hg⟩ := orbit_eq.mp h
  unfold mass
  rw [← Equiv.sum_comp g.π (fun i ↦ if y.δ i = b then hits (y.twice i) k else 0)]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hd,hw⟩ := hg i
  rw [hd]
  rcases g.signs i with he|he
  · rw [he,one_mul,Int.cast_inj] at hw
    rw [hw]
  · rw [he,neg_one_mul,← Int.cast_neg,Int.cast_inj] at hw
    rw [hw,hits_neg]

private def occurs (n k i : ℕ) : ℕ :=
  if weight n i = (k : ℤ) then 1 else 0

/-- The difference at two consecutive weights of the same parity singles
out exactly the strings with highest weight `k`. -/
private theorem occurs_step (n k : ℕ) :
    (∑ i ∈ Finset.range n, occurs n k i) =
      (∑ i ∈ Finset.range n, occurs n (k+2) i) + if n = k+1 then 1 else 0 := by
  have hz : occurs n k n = 0 := ite_eq_right (by unfold weight; omega)
  have h₀ : occurs n k 0 = if n = k+1 then 1 else 0 := by
    unfold occurs weight
    split_ifs <;> omega
  have h₁ (i : ℕ) : occurs n (k+2) i = occurs n k (i+1) := by
    unfold occurs weight
    split_ifs <;> omega
  have h := (Finset.sum_range_succ (occurs n k) n).symm.trans
    (Finset.sum_range_succ' (occurs n k) n)
  rw [hz, add_zero, h₀] at h
  simp only [h₁]
  exact h

private theorem hits_sum (n k : ℕ) :
    (∑ i : Fin n, hits (weight n i.val) k) =
      2 * ∑ i ∈ Finset.range n, occurs n k i := by
  have hv (i : Fin n) : -weight n i.val = weight n (Fin.revPerm i).val := by
    change -weight n i.val = weight n i.rev.val
    rw [Fin.val_rev]
    unfold weight
    omega
  unfold hits
  simp only [hv,Finset.sum_add_distrib]
  change (∑ i : Fin n, occurs n k i.val) +
    (∑ i : Fin n, occurs n k (Fin.revPerm i).val) = _
  rw [Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ occurs n k i.val), two_mul,
    Fin.sum_univ_eq_sum_range (occurs n k)]

variable [Fintype J]

def blocks (n : J → ℕ) (σ : J → Bool) (b : Bool) (l : ℕ) : Finset J :=
  Finset.univ.filter fun j ↦ σ j = b ∧ n j = l

theorem mem_blocks {b : Bool} {l : ℕ} {j : J} :
    j ∈ blocks n σ b l ↔ σ j = b ∧ n j = l := by simp [blocks]

variable [Fintype I]

private theorem mass_blocks (e : Coords n ≃ I) (σ : J → Bool) (b : Bool) (k : ℕ) :
    mass (parameter σ e) b k = ∑ j, if σ j = b then
      2 * ∑ i ∈ Finset.range (n j), occurs (n j) k i else 0 := by
  unfold mass
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : σ j = b <;> simp [h,hits_sum]

/-- Explicit inversion of the signed string multiplicities. -/
theorem mass_step (e : Coords n ≃ I) (σ : J → Bool) (b : Bool) (k : ℕ) :
    mass (parameter σ e) b k =
      mass (parameter σ e) b (k+2) + 2 * (blocks n σ b (k+1)).card := by
  rw [mass_blocks, mass_blocks, blocks, Finset.card_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : σ j = b
  · simp only [h, ite_true, true_and]
    rw [occurs_step, Nat.mul_add]
  · simp [h]

/-- The full Weyl orbit determines every positive block length with its
compact character. This also works for two different families of blocks. -/
theorem recover [Fintype K] {W : Subgroup (SignedPerm I)}
    (h : orbit W (parameter σ e) = orbit W (parameter τ f)) (b : Bool)
    {l : ℕ} (hl : 0 < l) :
    (blocks n σ b l).card = (blocks m τ b l).card := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have he := mass_orbit h b k
  rw [mass_step, mass_step f, mass_orbit h b (k+2)] at he
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_left_cancel he)

end BMSZ.Counting.BlockSigns
