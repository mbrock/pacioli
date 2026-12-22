# Inventory is a homotopy

We found the dispatch book and the receiving book of a first-in,
first-out (FIFO) warehouse. We lost the stock sheets.

Each book gives us a word for each day. `ab` means one `a` followed
by one `b`. A stock sheet would give us another word, oldest first.
Replacing an old `a` with a fresh one in the same position leaves the
word unchanged.

| | Delivered | Received | Could we have closed with exactly what we opened with? |
| --- | --- | --- | --- |
| Monday | `ab` | `ba` | Yes. Open with `a`. |
| Tuesday | `ab` | `ab` | Yes. Open empty. |
| Both days | `abab` | `baab` | **No.** |

On Monday we had `a`, took in `ba`, sent out `ab` and had `a` again.
On Tuesday we could simply have passed everything through. Each day
admits a perfectly good explanation. The explanations disagree about
what was in the warehouse at midnight.

Can we find better explanations? Let's give up even the requirement to
restore the opening stock each night. All we want is to come back on
Tuesday evening to whatever we had on Monday morning. We can choose
any opening word, as long as we like, and let the stock at midnight be
whatever the business makes it.

Still impossible. Write `abab` round the rim of a wheel. No matter
where we start reading, we get `abab` or `baba`. The receiving book
says `baab`.

The business itself is quite possible. Open with `abab`, deliver it
all and close with `baab`. We even have the same quantities of both
goods as we had at opening. What we can't restore is the order.

Why should a warehouse have anything to do with a wheel? And how did
we manage to lose the ability to join two accounting periods together?

## The stock sheet gives us a path

At any cut in the books, ask the customer to read out everything we
have delivered so far. Ask the supplier to do the same for everything
we have taken in, including our opening stock. To get from the first
answer to the second, append **everything we still owe**, in order.

Draw the [custody equation](CUSTODY.md#consolidation-works-before-we-count-anything)
for one shift. Read paths in the order we travel them, so `xR` means
first `x`, then `R`.

```text
                       D  delivered
      customer     • ─────────────────▶ •
                   │                    │
          opening  │ x                y │  closing
                   │                    │
                   ▼                    ▼
      supplier     • ─────────────────▶ •
                       R  received

                         xR = Dy
```

The vertical arrows point **towards the supplier**, against the flow
of goods. At the start of Monday we have to add `a` to what the customer
has seen. At the end we have to add `a` again. Both routes across the
square spell `aba`. The two occurrences of `a` have different places
in that word. We handed over the old one and kept the new one.

Take the category with one object, an arrow for each word, the empty
word as identity and concatenation as composition. The four dots in
the picture all denote that one object. In its **arrow category** the
objects are words and the arrows are commuting squares. An arrow from
`x` to `y` is precisely a [Flow](src/Pacioli/Custody.agda).

We already know how to paste these squares in two directions.

* Put Tuesday to the right of Monday. `then` needs the **same stock**
  on the shared edge. It concatenates the two dispatch books and the
  two receiving books.
* Put a second warehouse above ours, nearer the customer. `pipeline`
  needs the **same handoff** on the shared edge. We read the vertical
  arrows downwards, so the downstream stock comes first.

With two warehouses and two days we can close each firm's books first
or consolidate the firms first. `interchange` says we get the same
outside square. In each case we had to keep the edge we intended to
glue along.

## We can recover the FIFO law from the shape of the books

Number the cuts starting at zero. Our clock has one arrow from `i` to
`j` whenever `i ≤ j`. Give every such interval on the top line the word
delivered during that interval. Do the same below for receipts. Each
line is a functor from the clock to the category of words. A zero-length
interval carries the empty word. Joining intervals joins their words
by concatenation.

The vertical arrows give a **natural transformation** from the delivery
functor to the receipt functor. Its component at noon is the inventory
at noon. Naturality says we may cross at noon and follow the receipts
until six, or follow the deliveries until six and cross there. It is
the FIFO law for that window.

Try building the books the other way round. [History](src/Pacioli/History.agda)
starts with the product of the clock and the little category `[1]`
whose only non-identity arrow goes from customer to supplier. In the
product we can go forwards in time, down from customer to supplier, or
both at once. A `Strip` labels **every** such arrow with a word and
obeys just two rules, `unit` and `paste`.

```text
                     noon        six
      customer         • ────────▶ •
                       │ ╲         │
                       │   ╲       │
                       │     ╲     │
                       │       ╲   │
                       ▼         ↘ ▼
      supplier         • ────────▶ •
```

There is only one arrow from the customer at noon to the supplier at
six. `paste` gives us two ways to compute its label. Equating them
gives `square`. We never asked for an inventory field or imposed a
separate condition on the order of deliveries.

Read the verticals and the one-tick squares and we have a `Run` in the
sense of [The books can balance forever](TIME.md). Conversely, `draw`
takes a run and labels the whole strip. For a diagonal, take the
deliveries over the window followed by the closing stock. `read-draw`
and `draw-read` recover every original window in one direction and
every original label in the other.

Here is one precise sense of the title. The **nerve** of a category
records its objects, arrows, composable pairs of arrows, and so on.
Taking nerves turns our functor on `clock × [1]` into a map

```text
    N(clock) × Δ¹  →  N(words)
```

Here `Δ¹` is the nerve of `[1]`, the simplicial interval. Its endpoints
give back the two histories. This is a **simplicial homotopy** between
them. Its interval direction runs across the warehouse.

We need the **particular** homotopy the stock sheets give us. If we
forget the directed labels and ask only for a continuous homotopy, the
clock contracts to its initial cut. Any two maps from it into a
path-connected space are homotopic. Even a warehouse that lost half
our shipment could pass that test.

## Close the books and we get a cylinder

There is a second way to see the square. Make a graph with one vertex
and an oriented loop for each letter. For `a` and `b` it looks like a
figure eight. A word tells us how to walk round the graph. Each letter
takes us away from the junction and brings us back.

The two routes across a custody square traverse exactly the same edges
in exactly the same order. They just stop to take stock at different
places. We can fill the square by sliding one parametrisation of that
walk into the other.

Suppose now that the closing stock is the opening stock, `y = x`. Glue
the two vertical sides together along `x`. The square becomes a cylinder.
One rim spells `D`, the other `R`. The inventory tells us the route
followed by the marked starting point as we go from one rim to the
other. Call that route the **seam**.

If we were to hold the starting point fixed throughout the deformation,
we would be asking for a *based* homotopy. Letting it travel gives a
*free* homotopy. Even with only one vertex, the marked point can make
quite a journey before it gets back to that vertex. On Monday it goes
once round `a`.

First solve the problem using only forward travel. [Period](src/Pacioli/Period.agda)
asks whether there **exists** a stock word `x` with `xR = Dx`.

```agda
cyclic : ∀ d r → Loop d r ⇔ Rotation d r
```

Cut `D` into two pieces `uv`. If `R` is `vu`, keep `u` in hand.
Both routes spell `uvu`. This is `turn`.

For the converse we can't just look for the stock as a prefix of `D`.
It may be much longer. Monday would also work with `aba` on hand, or
`ababa`. Instead, suppose the stock starts with `a` and there is at
least one delivery. The first delivery has to be `a`. Cancel it:

```text
    stock = ax       delivered = ad

    ax R = ad ax
     x R = da x
```

We have the same problem with one less letter in hand and the dispatch
book rotated one place. `peel` continues until the stock is empty, when
the two books agree, or the dispatch book is empty, when the receiving
book must be empty too. Moving the cut back gives the desired rotation.

There is a warehouse proof that rotations compose. If `D` can turn into
`M` and `M` into `R`, let `M` be the internal handoff between two
returning warehouses. Consolidate and apply `peel` to the combined
stock. This is `rot-trans`. We composed **across the pipeline**. Our
failed attempt to join Monday to Tuesday was **along the clock**.

When we can compare letters for equality, `loop?` tries the finitely
many cuts of the dispatch book. Even a negative answer says something
about *every* possible opening stock. Try `agda -I src/Pacioli.agda`
and enter these lines one at a time:

```agda
Circuits.opening "ab"   "ba"
Circuits.opening "ab"   "ab"
Circuits.opening "abab" "baab"
```

We get `just "a"`, `just ""` and `nothing`. We have found witnesses
for the two days separately and ruled out a common explanation for
the whole period.

## Even a trip backwards can give us a forward inventory

On the figure eight we can walk either way round an edge. Write `A`
for the return along `a`, and `B` for the return along `b`. These
letters belong to our reasoning about paths. A reverse delivery is
no part of the warehouse contract.

[Homotopy](src/Pacioli/Homotopy.agda) gives two rules for comparing walks.

* In `Based` we can insert or erase an immediate return, such as `aA`
  or `Aa`, anywhere in the written word.
* In `Free` we can also move the cut. In particular, we can erase a
  return that straddles the end and the beginning.

There may be any finite number of moves in either direction. Here is
`Circuits.detour`. Insert one return, move the cut and erase a
**different** return.

```text
    ab  →  aAab  →  Aaba  →  ba
```

`conjugacy` gathers a whole free homotopy between `p` and `q` into one
seam `x` such that `px` and `xq` agree up to based homotopy. Moving the
cut past a prefix adds that prefix to the seam. Conversely, given such
a seam, write `X` for the way back along it, reversing both the order
and the direction of its edges. Then

```text
    p  →  pxX  →  xqX  →  qXx  →  q
```

This is the usual conjugacy of loops, in the shape of our custody
equation. But it allows backwards edges in `x` and cancellations in
the square. Why should it ever give us **actual goods** we could have
kept on hand?

The trick is to get rid of insertions. Suppose two people spot returns
to erase on the same circle. If they spot the same pair, they agree up
to the cut. If the pairs overlap, as in `aAa`, either erasure leaves
`a`. If the pairs are disjoint, each person can still erase the other
pair. The results meet after at most one more move on either side.

This little diamond lets us push a deletion past a whole sequence of
deletions and recuts. `common-reduct` uses it to turn any zigzag into
two routes to a common word, neither of which ever adds a letter.
When both starting words are **cyclically reduced**, meaning they have
no immediate return even across the cut, the only moves left on either
route are rotations. That proves `classification`.

Forward words are already cyclically reduced. So **two forward words
can be the deliveries and receipts of a returning FIFO exactly when
they are freely homotopic**. Here `walk` takes every edge forwards and
`W.Loop` is the warehouse question from `Period`:

```agda
free-period : ∀ d r → W.Loop d r ⇔ Free (walk d) (walk r)
```

Give the backwards direction of this proof the detour above. It
computes the inventory `a`. [Circuits.in-hand](src/Pacioli/Homology.agda)
checks the result by `refl`.

## A walk can post zero without contracting

Keep a T-account of our walk. Each time we go round a loop in the
chosen direction, debit one unit of its letter. Each time we go the
other way, credit one. We have chosen the [debit embedding](FOUNDATIONS.md#a-completion-specifies-a-map-into-the-group)
for forward travel. Reversing the convention reverses the account.

The amounts are now **bags** of letters. We can add them by concatenating
lists and compare them up to permutation. [Homology](src/Pacioli/Homology.agda)
uses these amounts in the same Pacioli group construction we used for
money. `winding-++` says joining walks adds their postings. `realise`
gives a walk for every T-term, down to the order of the letters on
each side before we even compare bags.

Moving the cut commutes two summands. Erasing a return removes the
same letter from both sides. Neither changes the group element. So
freely homotopic walks have the same **winding** (`invariant`). For
forward words, equal winding means precisely equal quantities of every
letter (`quantities`).

The Pacioli group of bags gives us the **first integral homology group**
of the graph. Each oriented edge is already a cycle, since both endpoints
are the one vertex. There are no two-dimensional cells whose boundaries
could impose further relations. We get one independent integer per letter,
with only finitely many nonzero in any one account. The Pacioli presentation
lets us do the calculation with unsigned entries all the way through.

For a failure of the converse, take the books for both days. Move the
cut in `baab` one place to get `aabb`. Compare it with `abab`.
`Circuits.same-counts` proves the windings agree. `Circuits.different-circuits`
proves that no free homotopy relates the walks.

Try to check Monday by following the dispatch book and then retracing
the receiving book. The way back from `ba` is `AB`.

```text
    ab followed by the way back from ab     abBA     ab // ba
    ab followed by the way back from ba     abAB     ab // ab
```

Both accounts are zero in the group. The first walk contracts: erase
`bB`, then `aA`. The second is the **commutator**. There is nowhere to
begin erasing, even on the circle. In Agda, `Circuits.zero-winding` and
`Circuits.not-contractible` are proofs about the very same walk.

Yet we just proved that `ab` and `ba` are freely homotopic. Why didn't
one trip undo the other? We joined them at their *written* starting
points. The seam was missing. `difference` says exactly what this test
decides:

```agda
difference : ∀ p q → Free (p ++ retrace q) [] ⇔ Based p q
```

Even allowing the difference loop to move its starting point can't
help it contract. A seam to the empty walk gives `px ≃ x`, and we can
cancel `x` by appending the way back.

## To keep asking a circular question we must remember the cut

Suppose we want to save a report of **one** boundary word tonight
and update it with tomorrow's business. Say that its equality is
[stable](ACCOUNTS.md#a-report-can-be-exact-and-still-be-a-bad-place-to-restart)
if two histories it identifies remain identified after we append the
same word to both. Allow any finite continuation.

Our first specification is that we must always be able to recover the
circular word. It's tempting to store the word up to rotation. Monday
and Tuesday show why that fails. `ab` and `ba` are the same circular
word. Append `ab` to both and now we can tell them apart.

That example is the general proof. To distinguish `d` from `r`,
**append `d` to both**. Every rotation of `dd` consists of two equal
halves. If `rd` is one of those rotations, length forces the join to
fall exactly in the middle. Hence `r = d`. We didn't need a special
marker letter or a longer alphabet. `pin-cut` proves this and
`all-futures` gives the consequence: we must distinguish every pair
of distinct forward words.

For signed walks, append the way back from `q` to both `p` and `q`.
The second walk contracts. By `difference`, the first contracts just
when `p` and `q` agree as based walks. Based homotopies survive every
continuation, so this is also sufficient. `signed-futures` gives the
exact amount of information to keep: the element of the fundamental
group, before passing to its conjugacy class.

## To forget the cut for good we must forget all order

Now reverse the specification. We insist that moving the cut must
**never** change the report. We still have to update it tomorrow. How
much information can we possibly retain?

Let `~` be any stable equivalence that identifies rotations. It lets
us append a common suffix. We can now prepend a common prefix too:

```text
    if u ~ v, then     wu ~ uw ~ vw ~ wv
```

The middle step uses stability. The outer two just move the cut.
Since `ab ~ ba`, we can put anything we like on either side of that
swap. We can make every permutation by adjacent swaps. So the report
has to identify **all** permutations. Bags themselves satisfy both
requirements. `Period.ForgetCut.perm` proves the bound is sharp.

Allow backwards travel and insist on identifying every free homotopy.
We can still permute the letters, now including the backwards ones.
We can also erase a pair of opposite letters. What have we forced?

Take two walks with postings `[d // c]` and `[e // f]`. Suppose they
pass Ellerman's cross-sum test. Append the **same** word to both walks:
all the letters of `c` followed by all the letters of `f`, going
forwards. Rearrange and clear the backwards letters.

```text
    first walk  +  c f     leaves    d f     going forwards
    second walk +  c f     leaves    e c     going forwards
```

The remaining words agree as bags. That's the cross-sum hypothesis.
To remove the common extension, append its retracing to both sides
and erase the round trips. The original walks must already have had
the same report.

This is `Homology.finest`. **We never asked the report to be additive.**
We didn't even give its answers a multiplication. We asked which histories
it may distinguish. Winding itself is stable and respects free homotopy.
Every other such equivalence identifies at least as much as it does.

| Histories | Least to keep to answer tomorrow | Today's comparison | Most to keep if we forget the cut for good |
| --- | --- | --- | --- |
| Forward | Exact word | Rotation | Bag |
| Signed | Based homotopy (π₁) | Free homotopy | Winding (H₁) |

Read each row outwards from today's comparison. On the left, equality
of reports must imply a match today. On the right, a match today must
imply equality of reports. In the language of partitions these are the
coarsest stable refinement and the finest stable coarsening.

Compare how we got to the Pacioli group in [the till calculation](TIME.md#one-common-run-forces-agreement-in-every-group).
There, requiring inverses erased a solvency condition. Here the based
walks **already have inverses**. What costs us the order is the freedom
to move the cut combined with the obligation to carry on.

## Open the cylinder and follow the two cursors

Return to Monday. Suppose we repeat it forever with `a` on hand.
The customer sees `ababab…` and the supplier sends `bababa…`. They
disagree from the first letter. Have we failed to settle our debts?

Unwind the figure eight into its universal covering tree. Start at a
root and label each vertex by the walk that got us there, erasing
immediate returns with the starting point fixed. In the part we can
reach by forward travel alone we have the familiar tree of finite
words. From `ab` we can go to `aba` or `abb`. There is only one way
to get to `aba` from the root without backtracking.

Put the customer at the root at time zero. Where should we put the
supplier? **At the end of the opening stock.** It was received before
we started keeping these books. Here are the positions on successive
evenings, including the opening cut:

```text
    customer      ∅       ab      abab      ababab       …
    supplier      a       aba     ababa     abababa      …
```

The two cursors follow the same branch. At handover the customer
always lands on an even position and the supplier on an odd one.
Still, every place the supplier visits, the customer eventually passes.

In `History.Strip`, `lift` says that on **any** arrow of the strip the
new position is the old position extended by that arrow's label.
`unique-lift` says the choice of the customer's starting position
forces all the others. Take the arrow from the origin to the point
in question. Its label tells us where to go.

```text
    output i  =  everything delivered up to i
    supply i  =  opening stock followed by everything received up to i
    supply i  =  output i followed by stock i
```

The last line, `gap`, is the lift of a vertical arrow. Fix a cut `i`
and pick any later cut `j`. For the customer to have caught up with
today's supply, we need `supply i` to be a prefix of `output j`.
Expand both sides:

```text
    output i  ++  stock i    ⊑    output i  ++  deliveries from i to j
```

Cancel `output i` from the front. What remains is exactly the
[settlement test](TIME.md#freeze-the-debt-and-let-the-queue-change)
for the debt we froze at `i`. This equivalence is `caught`.

## Settlement is equality at infinity

Describe the limiting word of a cursor by all the finite words that
ever occur as prefixes of its position. This works for a letter that
arrives in the middle of a shift. It also works for a business that
closes for good after sending four bytes. We needn't decide whether
there will be infinitely many deliveries.

```agda
settlement-at-infinity : ∀ r → Settles r ⇔ SameLimit (draw r)
```

Conservation gives one inclusion for free. Every prefix seen by the
customer is already on the supplier's side at the very same cut.
If every debt settles, `caught` gives the other inclusion: every
supplier prefix passes to the customer at some later cut.

Conversely, assume the limits agree. Take **the entire supply word at
`i`** as the finite prefix to look for. We get a cut `j` where the
customer has covered it. The witness might predate `i`. Use the later
of `i` and `j`, since neither cursor can lose letters. Now `caught`
gives a receipt for the whole debt at `i`.

Try the two crews from [the photographs](TIME.md) and the writer from
[the short-write loop](TIME.md#a-short-write-tells-us-where-to-resume):

```agda
Handover.cursors Shifts.Moving.history 2
Handover.cursors Shifts.Moving.history 6
Handover.cursors Shifts.Stalled.history 6
Handover.cursors ShortWrites.Loop.history 3
Handover.cursors ShortWrites.Loop.history 4
```

| Run | Cut | Customer | Supplier |
| --- | ---: | --- | --- |
| Moving | 2 | `ab` | `ababab` |
| Moving | 6 | `ababab` | `ababababab` |
| Stalled | 6 | ∅ | `abab` |
| Short writes | 3 | `ab` | `abcd` |
| Short writes | 4 | `abcd` | `abcd` |

The writer reaches the same finite vertex on both sides. The stalled
crew stays at two distinct finite vertices. For the moving crew,
`Handover.apart` proves the cursors differ at **every** cut, while
`Handover.lag` proves `output (4 + i) ≡ supply i` for **every** `i`.
Four letters apart forever, four shifts behind, the same end of the
tree.

## Which zero are we looking at?

Post a whole custody square to the Pacioli group of bags. `Homology.balance`
gives the stock equation commodity by commodity:

```text
    [received // delivered]  ≈  [closing // opening]
```

For a returning shift this is zero. What if we ask for the winding of
**one rim** of the cylinder instead? The two rims have equal winding,
and since every letter travels forwards, a rim winds zero times exactly
when it is empty.

`History.circulation` proves that if we repeat a returning shift forever,
the two cursors have the same limit exactly when we opened empty **or**
the delivery rim has nonzero winding. This is the [service light](TIME.md#one-light-per-shift-suffices)
again. A quiet warehouse with nothing on hand owes nobody anything.
A quiet warehouse with one letter on hand keeps it forever.

The net account was right in both cases. We asked it how much the
contents of the warehouse changed. To find out whether the goods were
moving we had to look at one door.

## What Agda checks

[Period](src/Pacioli/Period.agda), [Homotopy](src/Pacioli/Homotopy.agda),
[Homology](src/Pacioli/Homology.agda) and [History](src/Pacioli/History.agda)
work with words, labelled arrows, edge moves and finite prefix witnesses.
An inhabitant of `Free p q` gives a finite zigzag of moves. An inhabitant
of `SameLimit` converts witnesses for each finite prefix in either
direction. Both constructions use ordinary inductive types.

The passage from a natural transformation to a homotopy of nerves is
the classical construction in John Rognes, *Lecture Notes on Algebraic
K-Theory*, [Proposition 7.1.17](https://www.mn.uio.no/math/personer/vit/rognes/kurs/mat9570v10/akt.pdf#page=181).
For the topological interpretation of the edge calculations see Allen
Hatcher, *Algebraic Topology*, §1.1, exercise 6 (free loops and conjugacy),
§1.A (graphs and covering trees) and Theorem 2A.1 (first homology as
abelianisation). The comparisons with continuous maps and singular
homology are background mathematics. The two directions of the FIFO
theorems, including the recovery of inventory from a zigzag of edge
moves, are constructions in the repository.
