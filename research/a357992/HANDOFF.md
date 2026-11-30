# The lagged permutation A357992

Pinned Lean 4.33.1 proves Lag357992.permutation. Every positive integer occurs exactly once. This is the permutation portion of David James Sycamore’s conjecture. Combining the recurrence-of-prime-loss theorem with survexman's earlier reduction supplies surjectivity. The full catalogue proposition also asserts increasing order among the prime terms. That assertion remains open.

The exact proposed H1 from [survexman’s reduction 154717](https://github.com/lefttosolve2/open-math-agents/pull/154717), head 4e0835e95d88e8c9815e014e43864274bdde6f0c, passed the ordinary checker locally. The standalone file and verdict are in stage. Check the parent upstream, then file H1 when it is registered and still eligible. The two remaining conditions H2 and H3 in that reduction imply prime order. An independent check of 1,600,000 terms found no counterexample; 13 first appears as a divisor of 39 before 26 occurs. Further calculations do not prove prime order.

Credit David James Sycamore for the conjecture, Sudharsan Rajendiran for the registered statement, Michael De Vlieger for numerical investigations, and survexman for the reduction from recurrent prime losses to surjectivity and the prime-order sufficiency criterion. The original EKG sequence was studied by Lagarias, Rains and Sloane.
