# Two cut tests for the unitarity argument

[Chapter 40](../../src/chapters/written_tailtests.tex) · [The corrected rules](../../../../papers/BMSZ_JAMS_correction.tex) · [#498](https://github.com/jiajunma/unipotentrepn/issues/498) · [#707](https://github.com/jiajunma/unipotentrepn/issues/707)

## PT1. The recursive parameters

At a fixed signature record the entire sequence of smaller signatures and twists. For a step to $C,M$ keep (PT1). There is no input bit at a tie or over empty $D$. Otherwise take both input bits. For a step to $B,D$ over a symplectic record with orthogonal precursor $(u,v)$ use (PT2). The smaller symplectic size $2m$ gives $a=P-2m+v$ and $b=Q-2m+u$. The two orthogonal tests concern the pair before its final total determinant. A post-twist changes only the second sign at length one. At positive depth one in $B$ take the post-twist with exponent one on either axis and both choices in the interior. Empty $B$ keeps the two seed signatures separately.

## PT2. Both tests and a surviving term

Use [M3–M4](marks.md) with the actual marks. For the middle step write $(i,j)$ for the cut. The heads after that step are $(m-u+i,m-v+j)$ by subtracting the old signature after the cut. Thus the outer first pair has counts $(a-j,b-i)$. A strict step always takes $(0,0)$. At a tie the first cut is available and the second is available exactly when the inner post-twist exponent is zero. This proves (PT3) by the three cases of (PT4), including the case when each positive sign occurs but they occur on different terms. Removing the first pair from an output determines the old cut by signature and restores the source diagram. Thus no coefficient merges. In either starred row use the single signed tail with zero excess and [D1](signed.md).

## PT3. Which data the marked cycle determines

For $B,D$ an outer determinant negates both marks at length one. It cannot identify two cycles with no outer determinant since the first marks are nonnegative, and when all vanish the second marks are strictly negative. After cancelling the outer bit a positive second mark somewhere detects post-twist exponent zero. For $C,M$ the shortened signatures in (PT5) recover the precursor. At a tie the input bit is zero. Otherwise undo the common twist and augmentation and apply the orthogonal test to read the bit, fixed at zero on empty $D$. All these tests apply to the predicted class.

## PT4. Recovering the shorter construction

By [RP5](rallis-pairs.md) and chapter 32 the marked test applies to the class of the constructed pair. Use [B6](cycles.md) to compare the cycles of two isomorphic pairs. Now PT3 fixes both groups and twists. Cancel the outer characters and apply the reverse direction of [(JH1)](../../src/chapters/written_polyhowe.tex) to the two occurrences with this same simple target. After cancelling the input twists the shorter pairs are isomorphic. Induction recovers the entire shorter record, giving injectivity on the recursive parameters. Starred parameters are read off from their single signed orbits.

## PT5. The upper count on these parameters

For $C,M$ the rank argument [PC2–PC3](exhaustion.md) assigns a smaller orthogonal construction with a final bit exactly when (PT1) allows that bit. At a tie with rank sum one short, a positive cut is detected by reflection. At full rank sum the input has both tests by [GR5](rotation.md) and PT2. For $B,D$ a tie with only the first test forces the second endpoint in (GE5) down from $b$ to $b-1$. This is precisely the subtraction by $\beta$ in (PT2). The bound from [GD2](uniform.md) equals (PT6). Together with [PG3](good-pairs.md) this proves exhaustion by the same simultaneous induction as chapter 33.

## PT6. Agreement with corrected paintings

For comparison, in [H1](histories.md) recover the one-column orthogonal tail from $(a,b)$ and the post-twist. Its exponent decides whether $d$ occurs. Parity of $a$ then decides $c$, and division by two gives both remaining counts. The image condition requiring $s$ or $c$ means $b\ge1$ without $d$ and $b\ge2$ with $d$. This is exactly the displaced endpoint of PT2. The last section of chapter 40 applies the local inverses with the whole interval in type $D$ and both labels in type $B$. This comparison uses no unrestricted recovery of a tail from an orthogonal cycle.
