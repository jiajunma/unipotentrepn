import CombUnipotent.Cartans.BFrames

/-! # Cross-action orbits on parameters modulo real Cartan coordinates -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Sum

variable {T A S R B G : Type} {e : B ⊕ G ≃ Axes T A S R}

abbrev CrossPoint (e : B ⊕ G ≃ Axes T A S R) :=
  MulAction.orbitRel.Quotient (RealWeyl T A S R) (Frame e)

namespace Frame

def point (v : Frame e) : CrossPoint e := Quotient.mk _ v

theorem point_eq (v z : Frame e) : v.point = z.point ↔ ∃ w : RealWeyl T A S R, w • z = v :=
  Quotient.eq

private def move (u : IntegralWeyl B G) : CrossPoint e → CrossPoint e :=
  Quotient.map (u • ·) (by
    rintro v z ⟨w,rfl⟩
    exact ⟨w,(commuting u w z).symm⟩)

instance : MulAction (IntegralWeyl B G) (CrossPoint e) where
  smul := move
  one_smul := by rintro ⟨v⟩; exact congrArg point (one_smul (IntegralWeyl B G) v)
  mul_smul := by rintro x y ⟨v⟩; exact congrArg point (mul_smul x y v)

theorem point_smul (u : IntegralWeyl B G) (v : Frame e) :
    (u • v).point = u • v.point := rfl

theorem same (v z : Frame e) :
    (∃ u : IntegralWeyl B G, u • v.point = z.point) ↔
      ∃ w : RealWeyl T A S R, w • v.data = z.data := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨w,hw⟩ := (point_eq z (u • v)).mp hu.symm
    exact ⟨w,congrArg Frame.data hw⟩
  · rintro ⟨w,hw⟩
    obtain ⟨u,hu⟩ := (fiber (w • v) z).mpr hw
    exact ⟨u,((point_eq z (u • v)).mpr ⟨w,(commuting u w v).symm.trans hu⟩).symm⟩

theorem fixes_iff (v : Frame e) (u : IntegralWeyl B G) :
    u • v.point = v.point ↔
      ∃ w : RealWeyl T A S R, w • v.data = v.data ∧
        realIncl w * v.chart = v.chart * block e u := by
  rw [eq_comm,← point_smul,point_eq]
  apply exists_congr
  intro w
  rw [Frame.ext_iff,and_comm]
  refine and_congr Iff.rfl ?_
  change realIncl w * (v.chart * (block e u)⁻¹) = v.chart ↔ _
  rw [← mul_assoc,mul_inv_eq_iff_eq_mul]

variable [Fintype T] [Fintype A] [Fintype S] [Fintype R] [Fintype B] [Fintype G]

private theorem integral_size (B G : Type) [Fintype B] [Fintype G] :
    occurrences (Sum.isRight (α := B) (β := G)) false = Fintype.card B := by
  simp only [occurrences_eq,Fintype.sum_sum_type]
  simp

def choice (v : Frame e) : Choice T A (Fintype.card B) := by
  have hc : v.data.goodAt ∘ (e.trans v.chart.π) = Sum.isRight := funext v.compatible
  refine ⟨v.data,?_⟩
  rw [← Assignment.goodAt_bad S R,← occurrences_reindex _ (e.trans v.chart.π),hc,integral_size]

theorem realized (e : B ⊕ G ≃ Axes T A S R) :
    Function.Surjective (choice (e := e)) := by
  intro x
  have he : occurrences (Sum.isRight ∘ e.symm) = occurrences (x.val.goodAt (S := S) (R := R)) := by
    have h : occurrences (Sum.isRight ∘ e.symm) false =
        occurrences (x.val.goodAt (S := S) (R := R)) false := by
      rw [occurrences_reindex,integral_size,Assignment.goodAt_bad,x.property]
    have hf := occurrences_total (Sum.isRight ∘ e.symm)
    have hg := occurrences_total (x.val.goodAt (S := S) (R := R))
    rw [Fintype.sum_bool] at hf hg
    funext i
    cases i
    · exact h
    · omega
  obtain ⟨p,hp⟩ := (occurrences_iff _ _).mp he
  refine ⟨⟨permute p,x.val,fun i ↦ ?_⟩,Subtype.ext rfl⟩
  simpa using hp (e i)

def reduced (v : CrossPoint e) :
    MulAction.orbitRel.Quotient (RealWeyl T A S R) (Choice T A (Fintype.card B)) :=
  Quotient.lift (fun x ↦ Quotient.mk _ (choice x))
    (by rintro x y ⟨w,rfl⟩; exact Quotient.sound ⟨w,Subtype.ext rfl⟩) v

theorem reduced_iff (v z : CrossPoint e) :
    reduced v = reduced z ↔ ∃ u : IntegralWeyl B G, u • z = v := by
  rcases v with ⟨v⟩
  rcases z with ⟨z⟩
  refine Iff.trans ?_ (same z v).symm
  change (Quotient.mk (MulAction.orbitRel (RealWeyl T A S R) _) (choice v) =
    Quotient.mk _ (choice z)) ↔ _
  rw [Quotient.eq]
  exact exists_congr fun _ ↦ Subtype.ext_iff

def reduction (e : B ⊕ G ≃ Axes T A S R) :
    MulAction.orbitRel.Quotient (IntegralWeyl B G) (CrossPoint e) ≃
      MulAction.orbitRel.Quotient (RealWeyl T A S R) (Choice T A (Fintype.card B)) := by
  refine Equiv.ofBijective (Quotient.lift reduced (fun v z ↦ (reduced_iff v z).mpr)) ⟨?_,?_⟩
  · rintro ⟨v⟩ ⟨z⟩ h
    exact Quotient.sound ((reduced_iff v z).mp h)
  · rintro ⟨x⟩
    obtain ⟨v,rfl⟩ := realized e x
    exact ⟨Quotient.mk _ v.point,rfl⟩

def crossOrbits (e : B ⊕ G ≃ Axes T A S R) :
    MulAction.orbitRel.Quotient (IntegralWeyl B G) (CrossPoint e) ≃
      Index (Fintype.card B) (Fintype.card T) (Fintype.card A) :=
  (reduction e).trans (Choice.orbits S R)

end Frame

end BMSZ.Counting.CartanB
