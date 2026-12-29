import CombUnipotent.LeviExtension.AxisOperator

/-! # Reading the generating condition directly on the punctured quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Punctured
open Module

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {s t : R} {L : Submodule R M} {f : M →ₗ[R] N}

theorem clear_denominator (h : Function.Surjective (away s f)) (y : N) :
    ∃ (n : ℕ) (x : M), f x = s ^ n • y := by
  obtain ⟨x,e⟩ := h (LocalizedModule.mk y 1)
  induction x using LocalizedModule.induction_on with
  | _ x a =>
    rw [away,LocalizedModule.map_mk,LocalizedModule.mk_eq] at e
    obtain ⟨b,he⟩ := e
    obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp (b * a).prop
    refine ⟨n,b.val • x,?_⟩
    rw [one_smul,← mul_smul] at he
    rw [map_smul,hn]
    exact he

theorem covers_iff [IsNoetherian R M] :
    Covers s t L ↔ Function.Surjective (away s (inclusion t L)) := by
  constructor
  · exact fun h ↦ (bijective_away h.agree).2
  intro h x
  refine ⟨⊤,Submodule.mem_top,inferInstance,fun y _ ↦ ?_⟩
  obtain ⟨n,x,hx⟩ := clear_denominator h ((multiples t M).mkQ y)
  obtain ⟨a,rfl⟩ := (multiples t L).mkQ_surjective x
  rw [inclusion_mk] at hx
  have he : (multiples t M).mkQ (s ^ n • y - a.val) = 0 := by
    rw [map_sub,map_smul,hx,sub_self]
  obtain ⟨z,hz⟩ := (multiple_zero _ _).mp he
  refine ⟨n,z,Submodule.mem_top,?_⟩
  rw [hz,sub_sub_cancel]
  exact a.prop

/-- Any coefficient-linear map descends through the power torsion. -/
def induced (s : R) (f : M →ₗ[R] N) : (M ⧸ killed s M) →ₗ[R] (N ⧸ killed s N) :=
  (killed s M).mapQ _ f <| by
    intro x hx
    obtain ⟨n,hn⟩ := (killed_iff _ _).mp hx
    exact (killed_iff _ _).mpr ⟨n,by rw [← map_smul,hn,map_zero]⟩

theorem cleaned_natural (h : Covers s t L) (D : End R M) (hd : ∀ x ∈ L, D x ∈ L)
    (x : (L ⧸ multiples t L) ⧸ killed s (L ⧸ multiples t L)) :
    cleaned h.agree (induced s (specialize t (D.restrict hd)) x) =
      induced s (specialize t D) (cleaned h.agree x) := by
  obtain ⟨y,rfl⟩ := (killed s _).mkQ_surjective x
  exact congrArg (killed s _).mkQ (natural t D hd y)

end BMSZ.Theory.LeviExtension.Punctured
