# The scalar Rallis lower bound on pairs

[Chapter 39](../../src/chapters/written_rallisbound.tex) · [The two sums](../../src/chapters/written_paintedcycle.tex) · [#3](https://github.com/jiajunma/unipotentrepn/issues/3) · [#16](https://github.com/jiajunma/unipotentrepn/issues/16)

## RP1. Only the scalar comparison

Take the block sizes of (DC2) from [T3](doubling.md). The ambient signature has half dimension $N-1,N+1,N,N$ in the four rows of (RB3), with the whole orthogonal group and the specified covering signs. Use the local [scalar 7.9](../../../CombUnipotent/Analysis/NativeRallisComplete.lean) and [scalar 7.10](../../../CombUnipotent/Analysis/NativeRallisAll.lean) on this ambient group. Transport the maximal plane in compact frames. Equation (RB4) is exact by compact projection, with the smaller scalar quotient at $N-2$ included in the last case. One still has the original continuous equivariant scalar maps before projection. Equation (RB5) is the nondegenerate Haar pairing on each upper quotient.

## RP2. The open integral onto the small sections

A maximal plane projecting onto the negative block is the inverse image of a graph over the middle. The graph coordinates and (RB6) give the prescribed compact covariance with the small half modulus. The determinant of the moving frame is the square root of the Gram determinant on the graph, giving (RB9). With both the character and its reciprocal the smaller exponent after removing the radial source exponent is $\kappa+1$. The bound $\mu>-\kappa-1$ gives absolute convergence. At a fixed compact type the truncated integrals use a fixed finite set of residual isotypes. Differentiate using the source dual test, as in (RB11). Compact approximation of bumps in graph coordinates proves surjectivity. The spherical product averages the last radial term of the absolute double integral, giving the pairing identity (RB12).

## RP3. Factoring through the two radicals

The adjoint and reversal on the first block identify the positive polarizations in (RB13) by [T1](doubling.md) and the compact vacuum laws of [V4](passage.md). All scalar compact types are covered by polynomial Gaussians by density and finite multiplicities in (RB4). Pull an ambient reciprocal test back to an upper scalar quotient. The resulting functional is compact finite and is represented by (RB5) on its finite support. Thus (RB12) becomes (RB15), with the determinant on the first input and the other determinant on the output in the second symplectic test. Both integrations are absolute by (PI6) and (DC2). Integration on the original group first kills the first radical and the next integration kills the second. Reciprocal tests separate by RP2. This gives (RB14) on the actual second integral modules.

## RP4. The smaller term is covered by algebraic lifts

The cokernel in (RB1) is a quotient of (RB16) since the two lifts of a smaller scalar vector differ by an upper one. In the first three rows there is no cokernel. In the last row apply (RB13) to the smaller signatures. Quotient the polynomial tensor with the original pair by the sum of the commuting relation spaces of [V5](passage.md), in either order. The two resulting algebraic lifts cover the cokernel. Every minor of size $N-1$ in the last moment vanishes through a space of size $N-2$, including size zero. At a doubled top of rank $N$ such a minor is a unit locally. Hence the cokernel has no rank there. Apply [B6](cycles.md) on the image to obtain the lower inequality (RB2).

## RP5. The two inequalities give every first class

The graded estimate [J6](regular.md) and the compact projections at the end of chapter 31 give (DC1) for the two integral quotients. [T6](doubling.md) and the fixed signature table (DC4) identify the geometric upper sum with the induced ranks in RP4. The upper and lower inequalities therefore agree. Each effective rank difference vanishes in each coordinate. A class of actual fibres of rank zero is zero, so the second chain in (DC1) consists of equalities of full classes. [T5](doubling.md) detects the first defect on the interval below the prediction, giving equality in the first chain. At size zero and one use the group projectors of T7. The surviving branch in [H4](histories.md) now proves nonvanishing on the prescribed signature. This proof uses only the input pair, the explicit paired oscillator spaces and the polynomial and integral quotients.
