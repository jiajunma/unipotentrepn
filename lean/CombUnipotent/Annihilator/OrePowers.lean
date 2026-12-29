import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Logic.Function.Iterate

/-! # Left Ore localization at powers of an ad-nilpotent element -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.OrePowers
open OreLocalization
open scoped Classical

theorem divide {A : Type} [Ring A] (f : A) (k : ℕ) (x : A)
    (hk : (fun z : A ↦ f*z-z*f)^[k] x = 0) (n : ℕ) :
  ∃ y : A, f^(k+n)*x = y*f^n :=
  by
    revert n
    revert hk
    induction k generalizing x with
    | zero =>
      intro hk n
      have hx : x = 0 := hk
      refine ⟨0, ?_⟩
      rw [hx, mul_zero, zero_mul]
    | succ k ih =>
      intro hk n
      induction n with
      | zero =>
        refine ⟨f^(k+1)*x, ?_⟩
        rw [pow_zero, mul_one]
      | succ n ih_n =>
        have hd : (fun z : A ↦ f*z - z*f)^[k] (f*x - x*f) = 0 := by
          exact (Function.iterate_succ_apply (fun z : A ↦ f*z - z*f) k x).symm.trans hk
        obtain ⟨b, hb⟩ := ih_n
        obtain ⟨c, hc⟩ := ih (f*x - x*f) hd (n+1)
        have hk' : k+(n+1) = k+1+n := by omega
        have hinner : x*f + (f*x - x*f) = f*x := by
          simp only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, add_neg_cancel, neg_add_cancel, add_zero, zero_add]
        have hbf : f^(k+1+n) * (x*f) = b * f^(n+1) := by
          rw [← mul_assoc, hb, mul_assoc, ← pow_succ]
        refine ⟨b + c, ?_⟩
        rw [add_mul, ← hc, ← hbf, hk', ← mul_add, hinner, ← mul_assoc, ← pow_succ f (k+1+n), show k+1+(n+1) = (k+1+n)+1 by omega]

theorem cancel {A : Type} [Ring A] (f : A) (k : ℕ) (x : A)
    (hk : (fun z : A ↦ f*z-z*f)^[k] x = 0) (n : ℕ) (hz : x*f^n = 0) :
  f^(k+n)*x = 0 :=
  by
    have hpre : ∀ (m : ℕ) (z : A),
        (fun z : A ↦ f*z - z*f)^[m] (z*f) = (fun z : A ↦ f*z - z*f)^[m] z * f := by
      intro m
      induction m with
      | zero =>
          intro z
          simp
      | succ m ih =>
          intro z
          simp only [Function.iterate_succ_apply', ih]
          rw [sub_mul]
          simp only [mul_assoc]
    have main : ∀ (k n : ℕ) (x : A),
        (fun z : A ↦ f*z - z*f)^[k] x = 0 → x * f^n = 0 → f^(k+n) * x = 0 := by
      intro k
      induction k with
      | zero =>
          intro n x hk hz
          have hx : x = 0 := by simpa using hk
          rw [hx, mul_zero]
      | succ k ih =>
          intro n
          induction n with
          | zero =>
              intro x hk hz
              have hx : x = 0 := by simpa using hz
              rw [hx, mul_zero]
          | succ n ihn =>
              intro x hk hz
              have hk' : (fun z : A ↦ f*z - z*f)^[k] (f*x - x*f) = 0 := by
                have h0 : (fun z : A ↦ f*z - z*f)^[k+1] x = 0 := hk
                rw [Function.iterate_succ_apply] at h0
                exact h0
              have hz0 : x * f^(n+1) = 0 := hz
              have hdx : (f*x - x*f) * f^(n+1) = 0 := by
                have hcomm : f * f^(n+1) = f^(n+1) * f :=
                  (pow_succ' f (n+1)).symm.trans (pow_succ f (n+1))
                exact calc
                  (f*x - x*f) * f^(n+1) = f * (x * f^(n+1)) - x * (f * f^(n+1)) := by
                    rw [sub_mul, mul_assoc f x (f^(n+1)), mul_assoc x f (f^(n+1))]
                  _ = f * (x * f^(n+1)) - (x * f^(n+1)) * f := by
                    rw [hcomm, ← mul_assoc x (f^(n+1)) f]
                  _ = 0 := by
                    simp only [hz0, mul_zero, zero_mul, sub_self]
              have hDxf : (fun z : A ↦ f*z - z*f)^[k+1] (x*f) = 0 := by
                have h0 : (fun z : A ↦ f*z - z*f)^[k+1] x = 0 := hk
                rw [hpre (k+1) x, h0, zero_mul]
              have hprod : (x*f) * f^n = 0 := by
                rw [mul_assoc x f (f^n), ← pow_succ' f n]
                exact hz
              have h1 : f^(k+1+n) * (x*f) = 0 := ihn (x*f) hDxf hprod
              have hexp : k + 1 + n = k + (n + 1) := by
                rw [Nat.add_assoc, Nat.add_comm 1 n]
              have h2 : f^(k+1+n) * (f*x - x*f) = 0 := by
                rw [hexp]
                exact ih (n+1) (f*x - x*f) hk' hdx
              have hexpand : f^(k+1+(n+1)) * x =
                  f^(k+1+n) * (x*f) + f^(k+1+n) * (f*x - x*f) := by
                have hidx : k + 1 + (n + 1) = k + 1 + n + 1 :=
                  (Nat.add_assoc (k + 1) n 1).symm
                exact calc
                  f^(k+1+(n+1)) * x = f^(k+1+n) * (f*x) := by
                    rw [hidx, pow_succ, mul_assoc]
                  _ = f^(k+1+n) * (x*f + (f*x - x*f)) := by
                    congr 1 <;> simp only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm,
                      add_neg_cancel, neg_add_cancel, add_zero, zero_add]
                  _ = f^(k+1+n) * (x*f) + f^(k+1+n) * (f*x - x*f) := mul_add _ _ _
              exact hexpand.trans (by rw [h1, h2, add_zero])
    exact main k n x hk hz

theorem bijective {A : Type} [Ring A] {X : Type} [AddCommGroup X] [Module A X] (f : A)
    [OreSet (Submonoid.powers f)] :
  Function.Bijective (fun x : OreLocalization (Submonoid.powers f) X ↦ f • x) :=
  by
    let s : Submonoid.powers f :=
      ⟨f, (Submonoid.mem_powers_iff f f).2 ⟨1, pow_one f⟩⟩
    have hsval : (s : A) = f := rfl
    have hnum : (numeratorHom (s : A) : OreLocalization (Submonoid.powers f) A) =
        f /ₒ (1 : Submonoid.powers f) := by
      rw [OreLocalization.numeratorHom_apply, hsval]
    have hb : Function.Bijective (fun a : OreLocalization (Submonoid.powers f) X ↦
        (numeratorHom (s : A) : OreLocalization (Submonoid.powers f) A) • a) :=
      (OreLocalization.numerator_isUnit s).smul_bijective
    rw [hnum] at hb
    simpa only [OreLocalization.oreDiv_one_smul] using hb

theorem clear {A : Type} [Ring A] {X : Type} [AddCommGroup X] [Module A X] (f : A)
    [OreSet (Submonoid.powers f)] (x : OreLocalization (Submonoid.powers f) X) :
  ∃ (n : ℕ) (y : X), f^n • x = y /ₒ (1 : Submonoid.powers f) :=
  by
    refine OreLocalization.ind (β := fun q => ∃ (n : ℕ) (y : X), f ^ n • q = y /ₒ (1 : Submonoid.powers f)) ?_ x
    intro r s
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff (s : A) f).mp s.property
    refine ⟨n, r, ?_⟩
    calc
      f ^ n • (r /ₒ s) = (f ^ n /ₒ (1 : Submonoid.powers f)) • (r /ₒ s) :=
        (OreLocalization.oreDiv_one_smul (f ^ n) (r /ₒ s)).symm
      _ = ((s : A) /ₒ (1 : Submonoid.powers f)) • (r /ₒ s) := by rw [hn]
      _ = r /ₒ (1 : Submonoid.powers f) := OreLocalization.smul_cancel

theorem torsion {A : Type} [Ring A] {X : Type} [AddCommGroup X] [Module A X] (f : A)
    [OreSet (Submonoid.powers f)] (x : X) :
  x /ₒ (1 : Submonoid.powers f) = 0 ↔ ∃ n : ℕ, f^n • x = 0 :=
  by
    constructor
    · intro h
      have h' : x /ₒ (1 : Submonoid.powers f) =
          (0 : X) /ₒ (1 : Submonoid.powers f) :=
        h.trans (OreLocalization.zero_oreDiv (1 : Submonoid.powers f) (X := X)).symm
      obtain ⟨u, v, h₁, h₂⟩ :=
        (OreLocalization.oreDiv_eq_iff).mp h'
      have hv : v • x = 0 := by
        change ((u : A) • (0 : X)) = v • x at h₁
        rw [smul_zero] at h₁
        exact h₁.symm
      have huv : (u : A) = v := by
        change (u : A) * (1 : A) = v * (1 : A) at h₂
        simpa only [mul_one] using h₂
      obtain ⟨n, hn⟩ :=
        (Submonoid.mem_powers_iff (u : A) f).mp u.property
      refine ⟨n, ?_⟩
      rw [hn, huv]
      exact hv
    · rintro ⟨n, hn⟩
      have h' : x /ₒ (1 : Submonoid.powers f) =
          (0 : X) /ₒ (1 : Submonoid.powers f) := by
        rw [OreLocalization.oreDiv_eq_iff]
        refine ⟨⟨f ^ n, (Submonoid.mem_powers_iff (f ^ n) f).2 ⟨n, rfl⟩⟩,
          f ^ n, ?_, ?_⟩
        · change (f ^ n) • (0 : X) = (f ^ n) • x
          rw [smul_zero, hn]
        · change (f ^ n) * (1 : A) = (f ^ n) * (1 : A)
          rfl
      exact h'.trans (OreLocalization.zero_oreDiv (1 : Submonoid.powers f) (X := X))

theorem exact_iff {A : Type} [Ring A] {X : Type} [AddCommGroup X] [Module A X] (f : A)
    [OreSet (Submonoid.powers f)] (x : X) (s : Submonoid.powers f) :
  (∃ y : X, y /ₒ (1 : Submonoid.powers f) = x /ₒ s) ↔
        ∃ (n : ℕ) (y : X), f^n • x = (f^n * s.val) • y :=
  by
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨u, v, huv, huv'⟩ := (OreLocalization.oreDiv_eq_iff).mp hy
      have hv : (u : A) * s.val = v := by
        simpa using huv'
      obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff (u : A) f).mp u.2
      refine ⟨n, y, ?_⟩
      change (u : A) • x = v • y at huv
      rw [← hn] at huv hv
      rw [← hv] at huv
      exact huv
    · rintro ⟨n, y, h⟩
      have hu : f ^ n ∈ Submonoid.powers f := by
        rw [Submonoid.mem_powers_iff]
        exact ⟨n, rfl⟩
      refine ⟨y, (OreLocalization.oreDiv_eq_iff).mpr ⟨⟨f ^ n, hu⟩, f ^ n * s.val, ?_, ?_⟩⟩
      · change (f ^ n) • x = (f ^ n * s.val) • y
        exact h
      · simp

end BMSZ.Counting.Continuation.AV.OrePowers
