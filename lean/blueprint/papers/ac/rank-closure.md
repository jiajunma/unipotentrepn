# From ranks to the ideal in the ten rows

JAMS 2.1, 4.6, 8.7, 8.9, 10.8 · #39, #51, #52, #386, #534, #539, #707

Use [chapter 41](../../src/chapters/written_rankclosure.tex) for the full argument. The following are separate entry points. The rank test is for a full complex matrix orbit. The final detection test is for an admissible pair with the compact group of the specified real form.

## NC1. Constructing the moves

In (NR1) convert ranks into prefix sums by taking the minimum over the cutting width. Let $H$ be the nonnegative difference of the dominating and dominated prefixes. Use the first positive excursion, from its first positive index to the next zero. Its rows in the smaller list form whole runs. A restricted run permits increasing its first row and decreasing its last. Otherwise an odd $H_i$ must cut a restricted run of the larger list, by parity and zero padding. Thus there is room to give two units to the first row, to the second, or one to each of the first two equal rows. Where the remaining difference first falls below two, take the two units from that row or from the equal pair starting there. The detailed order checks in (NR2)–(NR3) keep all differences nonnegative and strictly decrease their sum. This produces the five moves without a theorem describing the covers.

## NC2. Realizing the full closure

On the changed chains retain the antidiagonal form. Add the two mutually skew arrows (NR4) to the downward shift. With nonzero parameter, exhibit independent ends in the images of the prescribed powers. The dimensions of those intersections with the kernel are successive rank differences. Telescoping over all powers shows the displayed lengths exhaust the dimension. This also deals with coalescing arrows and chains of length zero. Specialize at zero and conjugate by every full isometry. Conversely minors are closed, giving (NR5). The linear calculation takes one box at each step. Only after this implication can bounds on all powers be used as a closure condition in the skew cases.

## NC3. Strict drop

In (NR6) the increase of the sum of squared heights is twice the sum of prefix differences. The largest possible parity correction has this size only for disjoint adjacent single transfers, all starting on rows of restricted parity. At the first such transfer the longer row is the last of its length in the original list. Its multiplicity would drop by one. Thus no distinct admissible shape has equal orbit dimension within the bounds. This calculation only requires the ranks and tangent dimension.

## NC4. Insertion at any depth

Use the good columns of H2 on the complex space, including when a starred form has no painting. For a bad length $k$, let $q$ count the columns longer than $k$. When the sign is $(-1)^q$, the next column agrees with $k$ modulo two. Remove earlier bad pairs to check this, keeping the parity of $q$. A cut between good paired slots of the required parity crosses a strict pair or a last singleton. A cut before the first orthogonal slot uses the dimension offset instead. Thus (NR7) excludes the exceptional insertion of I1. Applying I2 and I3 then gives a single plane without any restriction on the order of the bad pairs.

## NC5. Two directions for the annihilator

Compute the orbit dimension from the list first. The central lower estimate for a proper ideal has this exponent by L5. Independently get the upper bound and the reduced ideal over the top by AM3, or by SR5 and then PB2. This gives (NR8). For (NR9), a pair killed by the greatest ideal inherits the symbol bound. Conversely the symbol bound together with the central scalars implies detection by comparing the growth of words with twice the dimension of the symbol support and using NC3. Under simplicity a strict containment of the stable core in the greatest ideal forces a strict drop by N3, contradicting the same lower estimate. Thus the ideal kills the pair. Equality of ranks for a surjection uses detection on its kernel. The scalar condition must reach the kernel independently of the target.
