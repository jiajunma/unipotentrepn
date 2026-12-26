import CombUnipotent.CountingProof.IntegralWeyl

/-! # Stabilizer of a lattice coset versus its integral reflection subgroup -/

noncomputable section

namespace BMSZ.Counting.Roots
open Equiv SignedPerm
open scoped Classical
variable {I J : Type}

open Dynkin Sum

/-- The congruence class of a coordinate modulo 2 is unchanged by negation. -/
def lattice (x : I → ℤ) : Subgroup (SignedPerm I) where
  carrier := {g | ∀ i, x (g.π i)%2 = x i%2}
  one_mem' := fun _ ↦ rfl
  mul_mem' {g h} hg hh i := (hg (h.π i)).trans (hh i)
  inv_mem' {g} hg i := by simpa using (hg (g.π⁻¹ i)).symm

theorem mem_lattice (x : I → ℤ) (g : SignedPerm I) :
    g ∈ lattice x ↔ ∃ z : I → ℤ, ∀ i, (x (g.π i) : ℂ) = g.ε i * x i + 2 * z i := by
  let v (i : I) := if g.ε i = 1 then x i else -x i
  have hv (i : I) : (v i : ℂ) = g.ε i * x i := by
    rcases g.signs i with h|h <;> norm_num [v,h]
  have hp (i : I) : v i % 2 = x i % 2 := by unfold v; split <;> omega
  constructor
  · intro h
    refine ⟨fun i ↦ (x (g.π i) - v i)/2,fun i ↦ ?_⟩
    rw [← hv]
    dsimp only
    have he : x (g.π i) = v i + 2 * ((x (g.π i) - v i)/2) := by
      have hh := (show ∀ i, x (g.π i)%2 = x i%2 from h) i
      have := hp i
      omega
    exact_mod_cast he
  · rintro ⟨z,h⟩ i
    have he := h i
    rw [← hv] at he
    have he' : x (g.π i) = v i + 2 * z i := by exact_mod_cast he
    have := hp i
    omega

variable {p q : ℕ} {x : I → ℤ} {y : J → ℤ}

theorem lattice_blocks (hx : Coset p x) (hy : Coset q y) (g : SignedPerm I) (h : SignedPerm J) :
    blocks (g,h) ∈ lattice (Sum.elim x y) := by
  rintro (i|j)
  · exact (hx _).trans (hx i).symm
  · exact (hy _).trans (hy j).symm

variable [Fintype I] [Fintype J]

theorem decompose (hx : Coset p x) (hy : Coset q y) (hne : p ≠ q)
    {w : SignedPerm (I ⊕ J)} (hw : w ∈ lattice (Sum.elim x y)) :
    ∃ g : SignedPerm I, ∃ h : SignedPerm J, blocks (g,h) = w := by
  have leftPres (i : I) : ∃ i', w.π (inl i) = inl i' := by
    have h := (show ∀ a, Sum.elim x y (w.π a)%2 = Sum.elim x y a%2 from hw) (inl i)
    cases e : w.π (inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j => simp [e,hx i,hy j,Ne.symm hne] at h
  have rightPres (j : J) : ∃ j', w.π (inr j) = inr j' := by
    have h := (show ∀ a, Sum.elim x y (w.π a)%2 = Sum.elim x y a%2 from hw) (inr j)
    cases e : w.π (inr j) with
    | inl i => simp [e,hx i,hy j,hne] at h
    | inr i => exact ⟨i,rfl⟩
  choose a ha using leftPres
  choose b hb using rightPres
  have ia : Function.Bijective a := (Fintype.bijective_iff_injective_and_card a).mpr
    ⟨fun i j he ↦ inl.inj (w.π.injective (by rw [ha,ha,he])),rfl⟩
  have ib : Function.Bijective b := (Fintype.bijective_iff_injective_and_card b).mpr
    ⟨fun i j he ↦ inr.inj (w.π.injective (by rw [hb,hb,he])),rfl⟩
  refine ⟨⟨Equiv.ofBijective a ia,fun i ↦ w.ε (inl i),fun _ ↦ w.sq _⟩,
    ⟨Equiv.ofBijective b ib,fun j ↦ w.ε (inr j),fun _ ↦ w.sq _⟩,
    SignedPerm.ext (Equiv.ext ?_) (funext ?_)⟩
  · rintro (i|j)
    · exact (ha i).symm
    · exact (hb j).symm
  · rintro (i|j) <;> rfl

def fullCoset (t : Dynkin) (x : I → ℤ) := weyl I t ⊓ lattice x

theorem block_weyl (g : SignedPerm I) (h : SignedPerm J) (t : Dynkin) :
    blocks (g,h) ∈ weyl (I ⊕ J) t ↔
    match t with
    | A => g ∈ weyl I A ∧ h ∈ weyl J A
    | D => parity g * parity h = 1
    | B | C => True := by
  cases t with
  | A =>
    constructor
    · rintro ⟨π,hπ⟩
      exact ⟨⟨g.π,SignedPerm.ext rfl (funext fun i ↦ congrArg (fun u ↦ u.ε (inl i)) hπ)⟩,
        ⟨h.π,SignedPerm.ext rfl (funext fun j ↦ congrArg (fun u ↦ u.ε (inr j)) hπ)⟩⟩
    · rintro ⟨⟨π,rfl⟩,⟨σ,rfl⟩⟩
      rw [blocks_permute]
      exact perm_mem _ _
  | D => simp [weyl,mem_even,blocks_parity]
  | _ => simp [weyl]

theorem nested (f : Family) (hx : Coset p x) (hy : Coset q y) :
    product I J (badType f) (goodIntegral f) ≤ product I J (badType f) (ambient f) ∧
    product I J (badType f) (ambient f) ≤ fullCoset (ambient f) (Sum.elim x y) := by
  constructor
  · rintro _ ⟨⟨g,h⟩,hh,rfl⟩
    refine blocks_mem.mpr ⟨hh.1,?_⟩
    have ht := hh.2
    cases f with
    | classical s => cases s <;> first | exact ht | exact Subgroup.mem_top _
    | _ => exact ht
  · rintro _ ⟨⟨g,h⟩,hh,rfl⟩
    refine ⟨(block_weyl _ _ _).mpr ?_,lattice_blocks hx hy g h⟩
    have hg : g ∈ weyl I (badType f) := hh.1
    have hh' : h ∈ weyl J (ambient f) := hh.2
    cases f with
    | classical s =>
      cases s <;> simp_all only [ambient,badType,weyl,mem_even,one_mul]
    | _ => exact ⟨hg,hh'⟩

end BMSZ.Counting.Roots
