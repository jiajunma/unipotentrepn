import CombUnipotent.Specht.PairingInduction
import CombUnipotent.CountingProof.PairedPerm

/-! # The signed permutation embedding of (7.5) and (7.6) -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv Paired SignedPerm
variable {I : Type} (e : Doubled I ≃ Fin n)

theorem generated [Fintype I] [DecidableEq I] (p : SignedPerm I → Prop)
    (hp : ∀ s : Perm I, p (permute s))
    (hf : ∀ g i, p g → p (g * SignedPerm.flip i)) (g : SignedPerm I) : p g := by
  suffices hall : ∀ s : Finset I, ∀ x : SignedPerm I, (∀ i ∉ s, x.ε i = 1) → p x from
    hall univ g (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    have e : x = permute x.π := SignedPerm.ext rfl (funext fun i ↦ hx i (notMem_empty _))
    exact e ▸ hp _
  | @insert i s hi ih =>
    intro x hx
    rcases x.signs i with h|h
    · apply ih
      intro j hj
      by_cases he : j = i
      · exact he.symm ▸ h
      · exact hx _ (by simp [he,hj])
    have he : x * SignedPerm.flip i * SignedPerm.flip i = x := by
      have hsq : SignedPerm.flip i * SignedPerm.flip i = 1 := by
        refine SignedPerm.ext rfl (funext fun j ↦ ?_)
        change (SignedPerm.flip i).ε j * (SignedPerm.flip i).ε j = 1
        exact (SignedPerm.flip i).sq j
      rw [mul_assoc,hsq,mul_one]
    rw [← he]
    apply hf
    apply ih
    intro j hj
    rw [mul_sign]
    by_cases hj' : j = i
    · simp [SignedPerm.flip,hj',h]
    · simp [SignedPerm.flip,hj',hx j (by simp [hj,hj'])]

def point (g : SignedPerm I) (x : Doubled I) : Doubled I :=
  (g.π x.1,if g.ε x.1 = 1 then x.2 else !x.2)

@[simp] theorem point_one (x : Doubled I) : point 1 x = x := by simp [point]

theorem point_mul (g h : SignedPerm I) (x) : point (g*h) x = point g (point h x) := by
  rcases g.signs (h.π x.1) with h₁|h₁ <;> rcases h.signs x.1 with h₂|h₂ <;>
    norm_num [point,h₁,h₂]

def toPairs : SignedPerm I →* Perm (Doubled I) where
  toFun g :=
    { toFun := point g
      invFun := point g⁻¹
      left_inv x := by rw [← point_mul,inv_mul_cancel,point_one]
      right_inv x := by rw [← point_mul,mul_inv_cancel,point_one] }
  map_one' := Equiv.ext point_one
  map_mul' g h := Equiv.ext (point_mul g h)

def inclusion : SignedPerm I →* Perm (Fin n) :=
  e.permCongrHom.toMonoidHom.comp toPairs

theorem inclusion_apply (g : SignedPerm I) (x) :
    inclusion e g (e x) = e (point g x) := by
  change e (point g (e.symm (e x))) = _
  rw [e.symm_apply_apply]

theorem inclusion_injective : Function.Injective (inclusion e) := by
  intro g h he
  have hpoint (x) : point g x = point h x :=
    e.injective (by rw [← inclusion_apply,← inclusion_apply,he])
  apply SignedPerm.ext
  · exact Equiv.ext fun i ↦ congrArg Prod.fst (hpoint (i,false))
  · funext i
    have he' := congrArg Prod.snd (hpoint (i,false))
    rcases g.signs i with h₁|h₁ <;> rcases h.signs i with h₂|h₂ <;>
      simp [point,h₁,h₂] at he' ⊢ <;> norm_num at he'

def standard : Pairing n := by
  let u := e.permCongr (Paired.swap I)
  have hu (x : Doubled I) : u (e x) = e (x.1,!x.2) := by
    change e (Paired.swap I (e.symm (e x))) = _
    rw [e.symm_apply_apply]; rfl
  refine ⟨u,Equiv.ext ?_,?_⟩
  · intro i
    obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective i
    rw [Perm.mul_apply,hu,hu]
    simp
  · intro i
    obtain ⟨⟨j,b⟩,rfl⟩ := e.surjective i
    rw [hu]
    simp

theorem standard_apply (x : Doubled I) :
    (standard e).val (e x) = e (x.1,!x.2) := by
  change e (Paired.swap I (e.symm (e x))) = _
  rw [e.symm_apply_apply]; rfl

theorem mem_standard (g : SignedPerm I) : inclusion e g ∈ wreath (standard e) := by
  rw [mem_wreath]
  apply Equiv.ext
  intro k
  obtain ⟨x,rfl⟩ := e.surjective k
  rw [Perm.mul_apply,Perm.mul_apply,inclusion_apply,standard_apply,standard_apply,inclusion_apply]
  simp only [point]
  split <;> rfl

end BMSZ.Counting.Matching
