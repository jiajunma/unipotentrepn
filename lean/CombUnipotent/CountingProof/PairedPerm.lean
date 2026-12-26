import CombUnipotent.CountingProof.SignedPerm

/-! # The group H and its character in Counting (8.1)--(8.2) -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm

variable {I : Type*}

abbrev Doubled (I : Type*) := I × Bool

/-- The two coordinates in any pair are permuted together,
with a common sign. Negative interchange is the extra generator. -/
def H (I : Type*) : Subgroup (SignedPerm (Doubled I)) where
  carrier := {g | (∃ p : Perm I, ∀ x, (g.π x).1 = p x.1) ∧
    ∀ x, g.ε x = g.ε (x.1,false)}
  one_mem' := ⟨⟨1,fun _ ↦ rfl⟩,fun _ ↦ rfl⟩
  mul_mem' := by
    rintro g h ⟨⟨p,hp⟩,hg⟩ ⟨⟨q,hq⟩,hh⟩
    exact ⟨⟨p*q,fun x ↦ (hp _).trans (congrArg p (hq _))⟩,fun x ↦ by
      rw [mul_sign,mul_sign,hg (h.π x),hg (h.π (x.1,false)),hh x,hq,hq]⟩
  inv_mem' := by
    rintro g ⟨⟨p,hp⟩,hg⟩
    have hi (x : Doubled I) : (g.π⁻¹ x).1 = p⁻¹ x.1 := by
      apply p.injective
      rw [← hp]; simp
    exact ⟨⟨p⁻¹,hi⟩,fun x ↦ by rw [inv_sign,inv_sign,hg (g.π⁻¹ x),
      hg (g.π⁻¹ (x.1,false)),hi,hi]⟩

variable {g : SignedPerm (Doubled I)}

theorem mem_H : g ∈ H I ↔ (∃ p : Perm I, ∀ x, (g.π x).1 = p x.1) ∧
    ∀ x, g.ε x = g.ε (x.1,false) := Iff.rfl

/-- Apply two independent permutations on the two lists. -/
def both (p q : Perm I) : Perm (Doubled I) where
  toFun x := ((if x.2 then q else p) x.1, x.2)
  invFun x := ((if x.2 then q⁻¹ else p⁻¹) x.1, x.2)
  left_inv := by rintro ⟨i,_|_⟩ <;> simp
  right_inv := by rintro ⟨i,_|_⟩ <;> simp

@[simp] theorem both_left (p q : Perm I) (i) : both p q (i,false) = (p i,false) := rfl
@[simp] theorem both_right (p q : Perm I) (i) : both p q (i,true) = (q i,true) := rfl

theorem both_mem (p : Perm I) : permute (both p p) ∈ H I :=
  ⟨⟨p,by rintro ⟨i,_|_⟩ <;> rfl⟩,fun _ ↦ rfl⟩

def swap (I : Type*) : Perm (Doubled I) :=
  Equiv.prodCongr (Equiv.refl I) ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩

@[simp] theorem swap_apply (i : I) (b : Bool) : swap I (i,b) = (i,!b) := rfl
@[simp] theorem swap_sq (I : Type*) : swap I * swap I = 1 := by
  ext ⟨i,b⟩ <;> simp

theorem swap_mem : permute (swap I) ∈ H I := ⟨⟨1,fun _ ↦ rfl⟩,fun _ ↦ rfl⟩

theorem both_swap (p q : Perm I) : both p q * swap I = swap I * both q p := by
  apply Equiv.ext
  rintro ⟨i,_|_⟩ <;> rfl

/-- Change both signs in one adjacent pair. -/
def negatePair [DecidableEq I] (i : I) : SignedPerm (Doubled I) :=
  ⟨1,fun x ↦ if x.1 = i then -1 else 1,by intro x; split <;> simp⟩

theorem negate_mem [DecidableEq I] (i : I) : negatePair i ∈ H I :=
  ⟨⟨1,fun _ ↦ rfl⟩,fun _ ↦ rfl⟩

variable [Fintype I]

theorem H_le : H I ≤ even (Doubled I) := by
  intro g hg
  have h := (mem_H.mp hg).2
  rw [mem_even,parity_apply,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,h (_,true),g.sq,Finset.prod_const_one]

def eta : H I →* ℂ where
  toFun h := ∏ i, h.val.ε (i,false)
  map_one' := by simp
  map_mul' g h := by
    obtain ⟨p,hp⟩ := (mem_H.mp h.prop).1
    have hh (i : I) : g.val.ε (h.val.π (i,false)) = g.val.ε (p i,false) := by
      rw [(mem_H.mp g.prop).2 _,hp]
    simp only [Subgroup.coe_mul,mul_sign,hh,Finset.prod_mul_distrib]
    rw [Equiv.prod_comp p (fun i ↦ g.val.ε (i,false))]

theorem eta_apply (h : H I) : eta h = ∏ i, h.val.ε (i,false) := rfl

theorem eta_negate [DecidableEq I] (i : I) : eta ⟨negatePair i,negate_mem i⟩ = -1 := by
  simp [eta_apply,negatePair]

/-- The character of the sign subgroup belonging to the chosen half. -/
def phase (g : SignedPerm (Doubled I)) (s : Perm (Doubled I)) (b : Bool := false) :=
  ∏ i, g.ε (s (i,b))

theorem phase_mul (g h : SignedPerm (Doubled I)) (s : Perm (Doubled I)) (b : Bool) :
    phase (g*h) s b = phase g (h.π*s) b * phase h s b := by
  simp [phase,Finset.prod_mul_distrib]

theorem phase_sq (g : SignedPerm (Doubled I)) (s : Perm (Doubled I)) (b : Bool) :
    phase g s b * phase g s b = 1 := by
  unfold phase
  rw [← Finset.prod_mul_distrib]
  simp [g.sq]

theorem phase_both (g : SignedPerm (Doubled I)) (s : Perm (Doubled I)) (p q : Perm I) :
    phase g (s * both p q) = phase g s := by
  simp only [phase,Perm.mul_apply,both_left]
  exact Equiv.prod_comp p (fun i ↦ g.ε (s (i,false)))

theorem phase_prod (g : SignedPerm (Doubled I)) (s : Perm (Doubled I)) :
    phase g s true * phase g s false = parity g := by
  rw [parity_apply,← Equiv.prod_comp s g.ε,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,Finset.prod_mul_distrib,phase]

end BMSZ.Counting.Paired
