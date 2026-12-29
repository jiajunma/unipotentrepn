import CombUnipotent.CountingProof.CartanSpecial
import CombUnipotent.CountingProof.DualVolumes

/-! # Conjugacy in Cartan frames of the actual dual group

Relative volume is relevant precisely in even orthogonal dimension.
The half-neutral elements use the same frames as the integral triples.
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

open BMSZ.Orbit.Orientation

/-- Compare the top wedges when the underlying family requires a choice. -/
def CartanFrame.Compatible (F G : CartanFrame D) : Prop :=
  match F, G with
  | .paired _ a _, .paired _ b _ =>
    formKind f = .orthogonal → residualDim f = 0 → a.det b = 1
  | _, _ => True

theorem CartanFrame.compatible_self (F : CartanFrame D) : F.Compatible F := by
  cases F with
  | linear _ _ => trivial
  | paired _ a _ => exact fun _ _ ↦ a.det_self

theorem OrientedBasis.det_eq {a b : Basis (Paired n 0) ℂ V} {v : Fin (2*n) → V}
    (ha : OrientedBasis D v a) (hb : OrientedBasis D v b) : a.det b = 1 := by
  have h := (wedge_iff (a.reindex (orderedPairs n)) (b.reindex (orderedPairs n))).mp
    (fun F ↦ (hb.2 F).trans (ha.2 F).symm)
  rw [Basis.det_reindex] at h
  have he : ⇑(b.reindex (orderedPairs n)) ∘ orderedPairs n = ⇑b := by
    funext i
    simp
  rwa [he] at h

theorem cartan_conjugate_iff (F G : CartanFrame D) (h : F.Compatible G)
    (x y : Fin n → ℤ) (hx : F.Diagonal X.val 1 x) (hy : G.Diagonal Y.val 1 y) :
    Conjugate X Y ↔ Roots.Conjugate (ambient f) x y := by
  cases F with
  | linear hl a =>
    cases G with
    | paired hn _ _ => exact (hn hl).elim
    | linear _ b =>
      have ht : ambient f = .A := by
        cases f with
        | classical s => cases s <;> contradiction
        | _ => rfl
      simp only [CartanFrame.Diagonal, one_mul] at hx hy
      rw [ht]
      exact linear_conjugate_iff hl a b x y hx hy
  | paired hn a ha =>
    cases G with
    | linear hl _ => exact (hn hl).elim
    | paired _ b hb =>
      obtain ⟨C, hC⟩ := classical_realization D hn
      simp only [CartanFrame.Diagonal, one_mul] at hx hy
      refine paired_conjugate_iff (X := X) (Y := Y) hC rfl a b x y ?_ ?_ hx hy ?_
      · intro i j
        rw [hC.form, ha, hC.sign]
        rfl
      · intro i j
        rw [hC.form, hb, hC.sign]
        rfl
      · exact fun he hd ↦ h (hC.orthogonal_iff.mp he) hd

theorem half_neutral_conjugate_iff (A A' : Triple D)
    (F G : CartanFrame D) (h : F.Compatible G) (x y : Fin n → ℤ)
    (hx : F.Diagonal A.H.val 1 x) (hy : G.Diagonal A'.H.val 1 y) :
    Conjugate ((2 : ℂ)⁻¹ • A.H) ((2 : ℂ)⁻¹ • A'.H) ↔
      Roots.Conjugate (ambient f) x y := by
  rw [conjugate_smul_iff (by norm_num : (2 : ℂ)⁻¹ ≠ 0)]
  exact cartan_conjugate_iff (X := A.H) (Y := A'.H) F G h x y hx hy

theorem oriented_conjugate_iff (ho : formKind f = .orthogonal) (hd : residualDim f = 0)
    {a b : Basis (Paired n 0) ℂ V} {v : Fin (2*n) → V}
    (ha : OrientedBasis D v a) (hb : OrientedBasis D v b) (x y : Fin n → ℤ)
    (hx : ∀ i, X.val (a i) = (pairedWeight x i : ℂ) • a i)
    (hy : ∀ i, Y.val (b i) = (pairedWeight y i : ℂ) • b i) :
    Conjugate X Y ↔ Roots.Conjugate (ambient f) x y := by
  obtain ⟨C, hC⟩ := classical_realization D (by rw [ho]; decide)
  have he := hC.orthogonal_iff.mpr ho
  refine paired_conjugate_iff (X := X) (Y := Y) hC hd a b x y ?_ ?_ hx hy
    (fun _ _ ↦ ha.det_eq hb)
  · intro i j
    rw [hC.form, he, ha.1]
  · intro i j
    rw [hC.form, he, hb.1]

end BMSZ.Counting.DualGroup
