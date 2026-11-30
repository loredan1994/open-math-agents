# The two anchored statistics in MathOverflow 290487

This proof addresses both conjuncts of `OMA.S_mo_290487.main` in the merged Lean statement. The pinned Lean proof of the entire construction is in FinalRoot.lean. FindStat posed the original question, including the four-statistic refinement, and SantaDemolisher contributed the public Lean statement. [FindStat's MathOverflow question](https://mathoverflow.net/questions/290487) · [Canonical Lean statement](https://github.com/lefttosolve2/open-math-agents/pull/116978/files)

## Simplifying the transformed statistics

Use one-based positions and values. Denote by $p$ the position of 1 in a word $w$, and for $n\ge2$ by $q$ the position of 2. Write $s=S(w)$ for the word obtained by preserving all left-to-right minima and sorting the values in the holes in descending order.

The holes cannot turn into new minima. At the $j$-th hole, let $m$ be the current record minimum. Each of the first $j$ original holes held a value greater than $m$, so the $j$-th largest original hole value is greater than $m$. Thus the left-to-right minima of $s$ are precisely the original ones. The record values decrease, and the hole values decrease. Consequently $s$ has no increasing triple. Its 1 remains at $p$. If $q<p$, the 2 was a record and remains at $q$. If $q>p$, the 2 remains to the right of 1, since a 2 left of 1 would be a record.

$K(s)$ lists the positions in $s$ of $2,3,\ldots,n,1$, in that order. An increasing triple in this list must end at its final position. Otherwise it would give three increasing positions of three increasing values of $s$. If the triple starts at its first position, its middle value must therefore be the position of any entry strictly between 2 and 1 in $s$. This gives $\max(p-q-1,0)$ triples. Every right-to-left maximum in $K(s)$ other than its final position is the position of an entry to the right of 1. Conversely all those positions are maxima since the part of $s$ following 1 decreases. Hence its number of such maxima including the final position is $n+1-p$.

For the left statistics, an ascent from first value $a$ to second value $b$ gives $n-b$ anchored triples. A descent gives none. For $n=1$ both anchored counts vanish and both refined tuples agree. The empty permutation has zero anchored counts.

## A weighted count for fixed first and second values

Fix $a$ and $b$ with $1\le a<b\le n$. Set $p=n+1-a$ and $q=b-a$, so $1\le q<p$. On the left restrict to permutations starting with $(a,b)$; on the right restrict to permutations with 1 at $p$ and 2 at $q$. We will also use the unrestricted-second version, in which only $a$ and $p$ are fixed. Both counts retain the record-count weight and a variable for marked adjacencies.

A left mark $e\in[1,n-1]$ requires $e,e+1$ to occur successively, in that order. A right mark $j\in[1,n-1]$ requires $w(j)=j+1$. Map a set $E$ of marked left edges to $J=\phi_a(E)$ by the permutation of $[1,n-1]$ given by
$$
\phi_a(e)=
\begin{cases}n-e,&e<a,\\e-a+1,&e\ge a.\end{cases}
$$
If $a>1$, the edge $a-1$ is forbidden on the left, as $a$ is first. It maps to the forbidden position $p$ on the right where 1 is prescribed. If $a=1$ both restrictions are vacuous. In the fixed-second case with $b>a+1$, the edges $a$ and $b-1$ are also forbidden. These map to $1$ and $q$, precisely the two additional positions forbidden because 2 is prescribed at $q>1$. When $b=a+1$, edge $a$ may be marked, and maps to the mark at position 1. There are no other incompatibilities.

Contract every maximal marked increasing run on the left to one object, ordered by its first value, and delete marked positions and their prescribed values on the right. Both operations are reversible by reinserting the required blocks or entries. Both leave $m=n-|E|$ objects. In the unrestricted-second count one object is fixed. In the fixed-second count two objects are fixed, except when $b=a+1$ and $a$ is marked, in which case only one is fixed on each side. Denote this number by $s_0$.

Contraction preserves the number of left-to-right minima, since the first value of each increasing run is the only one that can contribute. Each deleted right-hand entry $j+1$ is never a right-to-left minimum: the $j-1$ earlier positions cannot contain all $j$ smaller values. Simultaneously deleting such entries preserves all right-to-left minima, since every deleted nonminimum has a later original right-to-left minimum below it.

The number of contracted left objects below the prescribed first one is
$$d=a-1-|\{e\in E:e<a\}|.$$
The left record count is one plus the left-to-right record count of these $d$ smaller objects in their induced order. If there is a prescribed second object, it is larger than the first and does not enter this set.

On the right the shifted position of 1 is $p'=p-|\{j\in J:j<p\}|$. Its suffix has length
$$m-p'=n-p-|\{j\in J:j>p\}|=d.$$
Here $p$ cannot be marked and $\phi_a$ maps the admissible edges below $a$ to positions above $p$. The right record count is one plus the right-to-left record count of that suffix. When a second entry is prescribed it occurs before 1, so all suffix positions are free.

For each side there are $(m-s_0)!$ completions, whose relevant induced orders are equally distributed over all $d!$ relative orders. On the left this follows by relabeling the specified smaller objects; on the right it follows by permuting the suffix positions. Reversal of those relative orders exchanges left and right records. Thus the two sides have identical record-count distributions for each individual set $E$ and corresponding $J$.

## Recovering the original joint distributions

Sum over all $|E|=j$. A permutation with $t$ successes then contributes $\binom tj$ times on its side, since any $j$ of its successes may be marked. Hence the two sides have equal binomial moments for the number of successes, in each fixed record fiber and each of the first-value or first-two-value restrictions. Binomial inversion, or triangular descending induction on $t$, gives equality in each exact success-count fiber.

For fixed $a$, each positive anchored count $K$ on the left corresponds to the unique $b=n-K>a$. On the right it is equivalent to $q=p-K-1=b-a$. Their weights therefore agree. The zero-anchor fibers agree after subtracting all positive-anchor fibers from the unrestricted-second count with that $a$. This proves the full four-statistic distribution. Its first-coordinate marginal gives the unrefined identity for positive $n$; the empty case was treated separately.

As an independent check of the construction, exhaustive enumeration through $n=8$ confirmed equality for each *individual* relabeled marked set, first-value or ascending-first-two fiber, and record count. There were 2,832 nonempty such keys at $n=8$. This check is separate from the proof for arbitrary $n$.
