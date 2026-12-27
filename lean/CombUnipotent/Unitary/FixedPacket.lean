import CombUnipotent.Unitary.Recursion

/-! # Inject the actual recursion into the packet using the top cycle -/

noncomputable section

namespace BMSZ.Theory.UnitaryLift
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.UnitaryFock
open Module LinearMap

namespace Data
variable (D : Data) (H : D.Inputs) {xs : DualPart} {cv : Bool}
  (hs : xs.SortedGE) (hp : ∀ k ∈ xs, 0 < k) (hg : TypeA.Good cv xs) (pq : Signs)

include H in
theorem fixed (u : UnitFixed (diagram xs hs) pq) :
    let t := pupFixed hs hp hg pq u
    let x := D.M.run true t
    t.group = (cv,pq) ∧ t.shape.colLens = xs ∧
      D.Simple (cv,pq) x ∧ D.annihilated (cv,pq) xs x ∧
      Unitarizable (D.M.rep (cv,pq) x) ∧
      Single (D.cycle (cv,pq) xs x) (unitaryFixedEquiv _ _ u).val.val := by
  let t := pupFixed hs hp hg pq u
  have he : t.group = (cv,pq) := Prod.ext rfl u.property
  have hl : t.shape.colLens = xs := YoungDiagram.colLens_ofColLens hp
  have p := D.run H t
  have hit := And.intro p.simple (And.intro p.ideal (And.intro p.unitary p.top))
  rw [he,hl] at hit
  exact ⟨he,hl,hit⟩

def construct (u : UnitFixed (diagram xs hs) pq) : D.Packet (cv,pq) xs :=
  let h := (D.fixed H hs hp hg pq u).2.2
  ⟨D.M.run true (pupFixed hs hp hg pq u),h.1,h.2.1⟩

theorem injective : Function.Injective (D.construct H hs hp hg pq) := by
  intro u v he
  have hu := (D.fixed H hs hp hg pq u).2.2.2.2.2
  have hv := (D.fixed H hs hp hg pq v).2.2.2.2.2
  change Single (D.cycle (cv,pq) xs (D.construct H hs hp hg pq u).val) _ at hu
  rw [he] at hu
  exact (unitaryFixedEquiv _ _).injective (Subtype.ext (Subtype.ext (single_unique hv hu)))

end Data

end BMSZ.Theory.UnitaryLift
