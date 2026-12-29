import CombUnipotent.AC.OrbitSingleValue

/-! # Totals from finite filtrations by small or elementary factors
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    {D S : ModuleCat.{0} R → Prop} {X Y Z : ModuleCat.{0} R} {d e : G}


/-- A finite filtration total. The internal nodes express actual short
exact sequences in the ambient class. -/
inductive total (D S : ModuleCat.{0} R → Prop) (v : ModuleCat.{0} R → G) :
    ModuleCat.{0} R → G → Prop
  | leaf {X : ModuleCat.{0} R} (hx : D X) (ht : single S X) :
      total D S v X (factorValue D S v X)
  | join {X : ModuleCat.{0} R} {a b : G} (hx : D X) (U : Submodule R X)
      (l : total D S v (ModuleCat.of R U) a)
      (r : total D S v (ModuleCat.of R (X ⧸ U)) b) : total D S v X (a+b)

variable (hd : subquotients D) (hs : subquotients S) (he : extensionsIn D S)
    (hp : ∀ U V : ModuleCat.{0} R, D U → D V → D (ModuleCat.of R (U × V)))
    (hz : ∀ U : ModuleCat.{0} R, Subsingleton U → S U)
    (h : additive S v)

variable (hc : scalarComparison D S)

include hd hs he hp hz h hc in
theorem total.iso (t : total D S v X d) (e : X ≃ₗ[R] Y) : total D S v Y d := by
  induction t generalizing Y with
  | leaf hx ht =>
    rw [single_iso hd hs he hp hz h hc hx ht e]
    exact .leaf (hd.1 e hx) ((single_parts hs).1 e ht)
  | join hx U _ _ l r =>
    apply total.join (hd.1 e hx) (U.map e.toLinearMap)
    · exact l (Submodule.equivMapOfInjective e.toLinearMap e.injective U)
    · exact r (Submodule.Quotient.equiv U (U.map e.toLinearMap) e rfl)

include hd hs he hp hz h hc in
theorem total.of_single (t : total D S v X d) (ht : single S X) : d = factorValue D S v X := by
  induction t with
  | leaf => rfl
  | join hx U _ _ l r =>
    obtain ⟨a,b⟩ := (single_parts hs).2 _ ht U
    rw [l a, r b, single_split hd hs he hp hz h hc hx ht U]

end BMSZ.AC.Orbit
