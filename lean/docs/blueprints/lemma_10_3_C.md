# Type C Shape Shifting in BMSZb Lemma 10.3

The Lean entry points in [ShapeShiftCFull.lean](../../CombUnipotent/CountingProof/ShapeShiftCFull.lean)
are `shapeShiftCEquiv` and `card_PBPSet_C_shapeShift`.
[ShapeShiftC.lean](../../CombUnipotent/CountingProof/ShapeShiftC.lean)
retains the old tool `shapeShiftC`, which edits only the first column on the left and whose hypotheses require the right diagram to remain unchanged.
Its identity special case verifies only the tool itself. The map below genuinely changes both shapes.

## Heights and Coordinates

Let the source be $(P,Q)$ and the target be $(P',Q')$. `ShapeShiftC.Rel` requires the first-column heights to satisfy

$$
(h_P,h_Q)=(k+1,m),\qquad (h_{P'},h_{Q'})=(m+1,k),\qquad 0\le k<m,
$$

with the respective heights of all other columns unchanged. This is precisely the shape-shifting condition in §10.2 when the first pair $(1,2)$ is added to $\wp$.
The magnitude of the height change on each side is $m-k$, which may exceed one.

All row and column indices below start at **zero**. The expression $P(c_1(\iota_\wp),1)$ in the paper
is `P.paint k 0`, and the last cell of the new left diagram is $(m,0)$. The two arguments of the old tool `shiftPaintP_C_concrete`
are the row indices of these two last cells. The second column having the same height as the original first column means that its height is $k+1$.

## Forward Map

Shrink the right diagram to the new shape, retaining the colors of all cells still in the diagram and filling the exterior with the default dot.
Modify the left diagram according to the following table, retaining the original colors of all unlisted cells. An empty interval requires no cells to be filled.

| Condition | Rows filled with $r$ in the first column | End of the first column | Other changes |
| --- | --- | --- | --- |
| (a.1) $P(k,0)\ne\bullet$, $k>0$ and $P(k-1,0)=c$ | $k-1\le i<m-1$ | Fill rows $m-1,m$ with $c,d$ | None |
| (a.2) All other cases with $P(k,0)\ne\bullet$ | $k\le i<m$ | Fill row $m$ with the original $P(k,0)$ | None |
| (b.1) $P(k,0)=\bullet$ and $P(k,1)=r$ | $k\le i<m$ | Fill row $m$ with $d$ | Change $P(k,1)$ from $r$ to $c$ |
| (b.2) All other cases with $P(k,0)=\bullet$ | $k\le i<m-1$ | Fill rows $m-1,m$ with $c,d$ | None |

If $P(k,1)=r$, the shape and uniqueness of $r$ within each row imply that the second column has height exactly $k+1$,
and $P(k,0)=\bullet$. `shapeShiftCEquiv_b1` verifies the color changes in this branch.

## Inverse Map

Write $A=P'(m-1,0)$ and $B=P'(m,0)$. Truncate the left diagram to height $k+1$, then handle the following cases in order.

1. If $A=c$, $k>0$ and $P'(k-1,0)=r$, restore the first cells of rows $k-1,k$ to $c,d$.
2. If $A=c$ and the preceding case does not apply, restore $(k,0)$ to a dot.
3. If $A=r$, $B=d$ and $P'(k,1)=c$, restore $(k,0)$ to a dot and $(k,1)$ to $r$.
4. In all other cases, restore $(k,0)$ to $B$.

Restore the cells with $k\le i<m$ in the first column of the right diagram. If the restored $P(k,0)$ is a dot,
fill $Q(k,0)$ with a dot as well, and fill the remaining restored cells with $s$. The corresponding cellwise formulas are
`shapeShiftCEquiv_Q` and `shapeShiftCEquiv_symm_Q`.

## Lean Proof

`ShapeShiftC.gridEquiv` uses $0,1,2,3$ to represent $\bullet,r,c,d$ in the left diagram,
and $4$ to mark positions outside the diagram. The dots in the left diagram determine all colors in the right diagram. Specifically, the dots must lie inside the right diagram,
and in every row of the right diagram containing column $j+1$, column $j$ must contain a dot. These two conditions ensure that each row of the right diagram contains at most one $s$.
The left diagram must also satisfy horizontal and vertical monotonicity, with no repeated $r$ horizontally and no repeated $c,d$ vertically.
Encoding and decoding are mutually inverse, so these conditions are equivalent to the project's `PBPSet .C` axioms.

`ShapeShiftC.patch` replaces only the first column and the candidate cell $(k,1)$ in the second column.
If $c$ occurs before the last cell in the first column of the source, it can occur only at $k-1$, and the cell below it must contain $d$.
The first column of the target contains no dots from row $k$ onward, and only $r$ can occur in that range before the penultimate cell.
These restrictions yield the branches in `ShapeShiftC.up` and `ShapeShiftC.down`,
allowing both validity in each direction and the cellwise inverse property to be verified in the encoding. Finally, `shapeShiftCEquiv`
uses the encoding equivalence to obtain a bijection between the two `PBPSet` types, then uses `Fintype.card_congr` to take cardinalities.

The proof here establishes shape shifting for the first pair. Proposition 10.2 concerns arbitrary sets of primitive pairs and still requires the corresponding descent or counting argument.
