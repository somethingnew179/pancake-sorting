# A computer-assisted $14/13$ lower bound for ordinary pancake sorting

Let $D(n)$ be the diameter for unsigned prefix reversals. We prove
$$
D(n)\ge \frac{14}{13}n-O(1).
$$
Two small finite verifiers are supplied. No search on a growing value of $n$ is used.

## 1. The source and a fee identity

Use the rank-ordered repetition of
$$
P=(1,3,6,2,5,8,4,7,9,\;11,13,10,12)
$$
on $13m$ pancakes. In each copy call ranks 1–9 **strong** and ranks 10–13 **weak**, with their translations to absolute ranks. Include a fixed bottom sentinel $13m+1$ in the adjacency graph but never flip it. All $13m$ source adjacencies are nontarget adjacencies.

Write $I,T$ for the source and target *undirected* adjacency sets. A flip removes the edge $xy$ at its cut and adds $hy$, where $h$ was the old head and $x$ is the new head. Charge each endpoint of a removed edge $e$ the fee $1-[e\in I]+[e\in T]$, and each endpoint of an added edge $e$ the fee $1-[e\in T]+[e\in I]$. All fees are nonnegative. At any vertex $v$, the total raw fee is
$$
2\bigl(\#\text{deletions at }v-\deg_I(v)+\deg_{I\cap T}(v)\bigr).
$$
Indeed, telescope the $I$ and $T$ indicators and use that the number of additions minus deletions at $v$ is $\deg_T(v)-\deg_I(v)$. In particular all total raw vertex fees are even. A **normalized** fee is raw fee divided by 2. If a sorting path has $F$ flips and the source has $g=|I\setminus T|$ gaps, the sum of normalized fees over all vertices is $2(F-g)$. In the original stack write $E=F-13m$.

## 2. Erasing unpaid weak blocks

Select all weak blocks of total fee zero in periods $2,\ldots,m-1$; write $w$ for their number. The guards of each selected weak block are the preceding strong maximum and the next strong minimum. Locally name them 0 and 5, and name the four intervening weak ranks 1 through 4. Their source is $[0,2,4,1,3,5]$, their target $[0,1,2,3,4,5]$.

Here is the finite weak lemma, checked by **weak_verify.py**. Retain the guards and the four weak labels; all other exterior runs are represented by a wildcard (the fixed bottom is separate). A flip can cut at a token boundary or inside a wildcard run. Require every old edge that touches a weak vertex to be source-only and every new edge that touches one to be target-only. This is necessary at zero weak fee. The finite accepting graph verifies the following for **every** projected path:

- The weak head is visited in one same-side excursion, or in one excursion on each side. There is no through passage or repeated excursion on a side.
- Outside an excursion, the four labels form a contiguous block between the two guards, in either whole orientation.
- For an excursion starting by deleting that side's ancestral exterior edge (a **detached** excursion), all four weak pancakes occupy the top four positions until the final return. For an excursion starting by adding that side's final exterior edge (a **pure** excursion), the four weak pancakes and the entry guard occupy the top five positions until the final return.

The local alphabet and the graph test are explicit in the script. It explores every reachable state, including a bad flag for any violation, and no accepting state has a bad flag. Abstract flips of length one and arbitrary wildcard lengths are allowed by the verifier, so it only enlarges the set of actual paths.

These facts imply exterior order restoration, not just endpoint restoration. For a detached excursion, entering reverses the prior exterior prefix as one rigid chunk, places it immediately below the four weak pancakes and joins its old head to the entry guard. All middle flips are confined to the top four. On return the unchanged exterior connector is cut, restoring the exterior prefix to its original orientation and order. The opposite guard and any exterior suffix remain in their order. For a pure excursion, all changes are within the four weak labels and the entry guard and the same guard returns to the head; exterior order is again restored. This argument also applies if the excursion sorts the weak block only partially.

Different selected weak blocks cannot share an excursion step: a pure edge incident to a weak block must be one of its own I/T edges, and no guard is an I/T neighbor of two weak blocks. An unprotected exterior connector to another selected weak would charge that weak, contrary to its selection.

Erase the four labels of every selected weak block, and erase its excursions. Each block consumes exactly five old and five new edges incident to it. Each excursion-internal move accounts for two such edits; a detached entry and return account for only one each. Thus the number of erased flips is $5w+e_0$, where $e_0$ counts the detached excursions (not necessarily blocks). Write $F'$ for the reduced length. The remaining flips project to ordinary prefix flips, or can be dropped if trivial, so $F'\le F-5w-e_0$.

Each deletion leaves a new permanent common adjacency between its two guards, the **stitch**. Outside that weak block's excursions the guards flank its contiguous weak body, so the projected stitch is never cut. The initial reduced gap count is $13m-5w$: four deleted labels and one new common adjacency per deletion. Every surviving edge edit has the same I/T classification: the only new common adjacencies are the stitches, and a stitch's guards could only meet in the original path inside its erased capsule, where any such connector is also erased. A detached connector can erase the fee of at most one exterior weak region: one of its endpoints is the strong entry guard, and the other is the only possible weak endpoint. Therefore the reduced path has at least $m-2-w-e_0$ normalized fees on the weak ranks of the retained blocks.

## 3. Strong-block certificates and the marker charge

Put a marker at each stitch. Call a top visit **positive** if the old left guard is the head and the old right guard is immediately below; call it **negative** in the opposite order. Each selected block with no detached excursion has at least one pure excursion. When it is erased, its entry guard is the top guard of the stitch, giving the respective signed top visit. Thus we can choose one signed top visit for each such block, obtaining $v\ge w-e_0$ chosen markers. Assign the marker to the strong block containing that head: the left maximum for a positive marker, or the right minimum for a negative marker. A strong block can be assigned at most two markers, one at each end. No shortest-path normalization is needed.

The nine exhaustive certificates in **strong_verify.py** establish the following for an interior strong block $Q=(1,3,6,2,5,8,4,7,9)$ in the reduced stack:
- Its nine strong vertices receive at least one normalized fee, irrespective of whether the previous and current weak blocks were erased.
- They receive at least two if there is the marked top visit at either adjacent protected stitch.
- They receive at least three if both marked visits occur.

Here is why the finite search is valid. Its variables are the protected edges, namely all current adjacency edges incident to the strong vertices. Their components are simple path packets. The possible old and target neighbors of every owned label are retained by name; the two neighboring weak-status choices determine those edges. An edge of $I\cap T$ incident to the strong ranks is precisely a sewn stitch, so it is forbidden to cut. At an exterior head, the search allows *arbitrary* orientations and permutations of the packets and an arbitrary available exterior singleton as the head. This only relaxes the physical problem. At an owned head, no flip is wholly exterior (the new edge touches that head); the search retains the true ordered and oriented packet concatenation until the next exterior head. For a protected cut both endpoints are retained and consecutive in that concatenation. Reversing the projected prefix and dropping newly isolated exterior vertices gives its next true packet concatenation. For an unprotected cut with an owned head, the new head is exterior; its pivot can be an exterior singleton or an exterior end at the beginning of a packet, and the search allows either. The start and final head are exterior for interior blocks. Anonymous exterior vertices can only matter while endpoints of temporary protected edges. At budget at most four, at most two such temporary edges with exterior endpoints can be live (each must pay its later deletion), and four wildcard identities suffice for these and any fresh cut endpoint. Renaming wildcard identities bijectively does not change any I/T class or feasible move. Degree and cycle tests forbid only impossible stack graphs. Thus every actual low-fee path is represented. Each NO check below is uncapped.

To replay:

    python3 weak_verify.py
    python3 strong_verify.py

The raw-fee budgets excluded are 0 (four contexts); 2 (two left-marker and two right-marker contexts); and 4 (both markers). Raw fees are even, giving the three normalized lower bounds above.

## 4. Summation

For $m\ge3$, charge the $m-2$ interior strong blocks. One marker, the negative visit for the weak block of period $m-1$, might be assigned to final strong block and is discarded. The strong fee floor in the reduced path is therefore $m-2+v-1$. Together with the retained weak fee floor,
$$
\begin{aligned}
2(E-e_0)&\ge 2\bigl(F'-(13m-5w)\bigr)\\
&\ge (m-2+v-1)+(m-2-w-e_0)\\
&\ge 2m-5-2e_0.
\end{aligned}
$$
It follows from integrality that $E\ge m-2$, i.e. $F\ge14m-2$.

Finally, diameter is nondecreasing: restricting an arbitrary sorting path to its smallest $N$ labels turns every flip into a (possibly trivial) prefix flip, so padding cannot reduce the worst-case distance on those $N$ labels. Taking $N=13\lfloor n/13\rfloor$ proves
$$
D(n)\ge14\lfloor n/13\rfloor-2
\qquad (n\ge39).
$$
The coefficient is strictly larger than $15/14$: $14/13-15/14=1/182$.

