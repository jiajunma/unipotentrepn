import CombUnipotent.CountingProof.PrincipalConjugacy
import CombUnipotent.CountingProof.CartanMultiplicity
import CombUnipotent.CountingProof.WeylCharacters

/-! # Linear lifts of conjugacy and the type A criterion

The scalar quotient acts by conjugation through any lift. The same
criterion works after a common nonzero rescaling.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots SignedPerm
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Model n f V} {X Y : lie D}

theorem conjugate_smul_iff {s : ℂ} (hs : s ≠ 0) :
    Conjugate (s • X) (s • Y) ↔ Conjugate X Y := by
  rw [conjugate_iff_intertwiner, conjugate_iff_intertwiner]
  refine exists_congr fun e ↦ and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  change s • Y.val (e v) = e (s • X.val v) ↔ _
  rw [map_smul, smul_right_inj hs]

theorem Conjugate.multiplicities {ι κ : Type*} [Fintype ι] [Fintype κ]
    (h : Conjugate X Y) (b : Basis ι ℂ V) (c : Basis κ ℂ V)
    (x : ι → ℤ) (y : κ → ℤ)
    (hb : ∀ i, X.val (b i) = (x i : ℂ) • b i)
    (hc : ∀ j, Y.val (c j) = (y j : ℂ) • c j) (a : ℤ) :
    Fintype.card {i // x i = a} = Fintype.card {j // y j = a} := by
  obtain ⟨e, _, he⟩ := (conjugate_iff_intertwiner X Y).mp h
  have hd (i : ι) : Y.val (b.map e i) = (x i : ℂ) • b.map e i := by
    rw [Basis.map_apply, he, hb, map_smul]
  exact (diagonal_multiplicity Y.val (b.map e) x hd a).symm.trans
    (diagonal_multiplicity Y.val c y hc a)

theorem linear_conjugate_iff (hl : formKind f = .linear)
    (b c : Basis (Fin n) ℂ V) (x y : Fin n → ℤ)
    (hb : ∀ i, X.val (b i) = (x i : ℂ) • b i)
    (hc : ∀ i, Y.val (c i) = (y i : ℂ) • c i) :
    Conjugate X Y ↔ Roots.Conjugate .A x y := by
  constructor
  · intro h
    let p := Equiv.ofFiberEquiv (f := x) (g := y)
      (fun a ↦ Fintype.equivOfCardEq (h.multiplicities b c x y hb hc a))
    refine ⟨permute p, perm_mem _ _, fun i ↦ ?_⟩
    have he : y (p i) = x i := Equiv.ofFiberEquiv_map _ i
    rw [permute_perm, permute_sign, one_mul, he]
  · rintro ⟨_, ⟨p, rfl⟩, hp⟩
    let e := b.equiv c p
    refine (conjugate_iff_intertwiner X Y).mpr ⟨e, by rw [linearGroup_gl D hl]; trivial, ?_⟩
    have ht : Y.val.comp e.toLinearMap = e.toLinearMap.comp X.val := by
      apply b.ext
      intro i
      have hi : (y (p i) : ℂ) = x i := by simpa using hp i
      change Y.val (b.equiv c p (b i)) = b.equiv c p (X.val (b i))
      rw [hb, map_smul, Basis.equiv_apply, hc, hi]
    exact fun v ↦ LinearMap.congr_fun ht v

end BMSZ.Counting.DualGroup
