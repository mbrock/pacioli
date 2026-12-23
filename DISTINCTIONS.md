# What the past makes possible

The night shift needs to know one thing about a four-place buffer.

> Can I put one more item in?

Yes. We write **yes** on the handover slip. The night shift puts one
item in, crosses out our answer and prepares a slip for the morning.

What should they write?

We might have left them one item or three. Either way we told the
truth. Either way they did exactly what we said they could do. In the
first case the answer is still yes. In the second it is now no.

There is no bad execution to exhibit here. **The error takes two good
executions to describe.** We gave the same account of two pasts that
made different futures possible.

Usually we start with the accounts and work out what we can say about
the business. Let's go the other way. Give the night shift the right to
keep asking that one question. Can we work out what books we have to
keep? And what happens if they also want a receipt when they close?

## Read down the column, then across the row

Write `W` for putting one item in and `R` for taking one out. Start
empty. Refuse a write when full and a read when empty. There are no
other customers. We can ask whether a whole plan will run without a
refusal, but we can't ask for the contents of the buffer or even how
many places are free.

Here are six possible pasts and five proposed plans. Start each test
afresh from the end of the past on its left.

| Past | `W` | `WW` | `WWW` | `WWWW` | `R` |
| --- | --- | --- | --- | --- | --- |
| Empty history | yes | yes | yes | yes | no |
| `W` | yes | yes | yes | no | yes |
| `WWR` | yes | yes | yes | no | yes |
| `WW` | yes | yes | no | no | yes |
| `WWW` | yes | no | no | no | yes |
| `WWWW` | no | no | no | no | yes |

Read down `WW`. We get a **subset** of the pasts, those after which
the plan is admissible. In the language of program logic, this is the
weakest precondition for running `WW` without refusal.

Read across `W`. We get a description of the possibilities we have
inherited. Now give the table a column for **every finite plan** and
put identical rows together. We get a **partition** of the pasts.

Cover all but the first test with your hand. We have just two blocks:
the full buffers and all the rest. Uncover `WW` and a third block
appears. Uncover `WWW`, then `WWWW`. We have five blocks. Will any
further test split one of them?

There is just one judgment in the table:

```text
    b ⊢ u      after b we may do u
```

Here is a slogan for the two readings. **A type describes what a
program requires of its past. An account describes what a past makes
possible in its future.** We could hand over the whole row, if only we
knew how to fit infinitely many answers on a slip of paper.

## Write permissions determine the net account

The two rows `W` and `WWR` look alike. Try to find a longer plan that
separates them. Each has one item in a buffer of capacity four. Both
will allow the same first request. If we carry it out, both will again
have the same number of items. We can go on like this for the length
of any proposed plan.

Now take two buffers with different stocks. Ask for **one more write
than the fuller buffer can accept**. The other buffer can accept them
all. For the two possible handovers `W` and `WWW` this gives `WW`.
The first write succeeds on both sides. The second is the morning
shift's question.

That's the whole proof. Let `h` count all successful writes since the
start and `t` count all successful reads. In a safe buffer of capacity
`N` we have `t ≤ h ≤ t + N`. There are `h − t` items and `N + t − h`
free places. Compare two such buffers of the same capacity:

```text
    same answers for every finite plan
        ⇔  same answers for bursts of writes alone
        ⇔  same number of free places
        ⇔  h + t′ = h′ + t
        ⇔  [h // t] ≈ [h′ // t′]
```

The last line is [Ellerman's equality of cross-sums](FOUNDATIONS.md#reversal-gives-inverses-before-we-choose-signs).
For `W` and `WWR` it says `[1 // 0] ≈ [2 // 1]` since 1 + 1 = 2 + 0.
No sixth block will appear.

We started with a rule about which programs may run and recovered
exactly the equality of the Pacioli group on these accounts. The
permitted stocks, from zero to capacity, aren't themselves a group.
We can't always add one.

[Permission](src/Pacioli/Permission.agda) proves the forward simulation
in `replay`, the write-only test in `burst` and `identify`, and the
equivalence in `permission`. Given unequal balances, `witness` **writes
a program** and proves it passes on one side and fails on the other.

## We can read the balance without a balance operation

Suppose somebody hands us an unfamiliar implementation. We know its
capacity. Its records are opaque. We have just one operation on a copy
of a record:

```text
    tryWrite : Record → Maybe Record
```

It must refuse exactly when full. On success it must give us the
record we would have obtained by saving the buffer after the write.
Being allowed to refuse whenever in doubt would change the problem.

Try it. If it works, take the new record and try again. Stop at the
first refusal or after `N` successes. The number of successes is the
free space. Subtract it from capacity and we have the balance. These
are hypothetical operations on records. We haven't filled a customer's
buffer with test data.

So a writer with no read operation has already told us enough to decide
**every mixed plan of reads and writes**. We can simulate the plan on
the recovered balance. Whether we can produce the writer's own record
after a read is a different question.

`Observer.Exact.recover` implements the measurement. `lower-bound` uses
it to tell apart the records obtained by writing zero, one, two, up to
`N` items into an empty buffer. There have to be at least `N + 1`
different record values. `Tickets` attains the bound: issue one ticket
per free place, spend one on a write, refund one on a read. Refuse to
spend the last ticket twice or refund more than we issued.

Nobody asked the implementer for a counter. We asked for a Boolean
decision **and the means to ask again**. That last clause bought us
the counter.

## In what sense are types and accounts dual?

David Ellerman starts his [logic of partitions](https://doi.org/10.1017/S1755020310000018)
with a precise duality. A subset comes with an inclusion into a set.
A partition gives a projection out of the set, sending each element to
its block. In the language of categories these represent subobjects
and quotient objects. Reverse the arrows in the definition of a
monomorphism and we get an epimorphism.

It is tempting to give the subset side of this story to types and the
partition side to accounts. But consider the work types already do.
Positive and even pick out overlapping collections of integers. The
constructors of `Maybe A` divide its inhabitants into cases. Giving
invoice numbers and customer numbers different types can introduce a
distinction absent from their machine representation.

In [Robert Harper's account of types](https://www.cs.uoregon.edu/research/summerschool/summer10/lectures/Harper-JSC92.pdf)
(§5), a *partial equivalence relation* does two jobs. It is symmetric
and transitive but needn't relate every term to itself. The terms it
relates to themselves belong to the type. On those terms it says which
ones count as equal. Harper calls these the *collecting* and
*quotienting* aspects of a type.

Our table suggests a complement to type checking. Take the judgment
that checks a program against a state. Now check **a proposed way of
forgetting state against the judgment**.

```text
    Insufficient account: ready
    After W    you saved yes.    WW is permitted.
    After WWW  you saved yes.    WW is refused at its second write.
```

That is the diagnostic we'd like a language to give. Agda already lets
us express both checks as types. The conjecture that accounting could
give a computational interpretation of partition logic, as typed lambda
calculi do for certain logics of propositions, goes much further. Even
the distributive laws familiar from subsets fail for partitions. What
we have here is a way to compute with some of Ellerman's distinctions.

## One lost distinction puts a whole drawer in doubt

Ellerman calls an ordered pair of things in different blocks a
*distinction*, or *dit*. In our table we can give a distinction some
content. To exhibit `a # b`, produce a column and show us a yes and a
no there, in either order.

Let `save` be the proposed handover. Compare two partitions of the
same pasts: group them by their rows of required answers, or group
them by the saved record. The record is **adequate** when the second
partition refines the first. We can read this condition either way:

```text
    Same record  ⇒  same answers.
    A test that separates the answers  ⇒  different records.
```

Every distinction the questions make must survive in the record.
[Distinctions](src/Pacioli/Distinctions.agda) proves the equivalence
in `Audit.refinement`. We assume we can decide each individual cell.
We needn't be able to enumerate either axis. In particular, knowing
how to check a proposed test doesn't give us a general procedure for
finding one in an infinite table. The buffer gave us such a procedure.

What if we want to know **where** the record fails? Apply Ellerman's
[partition implication](https://doi.org/10.30538/oms2025.0250) (§§2–4)
in this order:

```text
    required answers  ⇒  proposed record
```

Put the pasts in drawers according to their records. Join two pasts
by an edge if they are in the same drawer and some test separates them.
Each edge is a lost distinction. Take connected components, counting
isolated points as singletons. This is the implication partition.

In a good drawer there are no edges. In an ambiguous drawer, take one
test that exposes the ambiguity. It divides the drawer into yeses and
noes, with at least one of each. Any two pasts on opposite sides are
directly connected. Any two on the same side can meet via **one** past
on the other side. So the whole drawer stays together.

```text
    ready = yes, tested with WW

       W   ───────────   WWW   ───────────   WWR
      yes                 no                 yes
```

There cannot be an edge between the two ends. We proved they agree on
every plan. Yet both belong in the same ambiguous drawer. This is the
difference between a witness against a **pair** of pasts and a warning
about a **value** someone might actually find on a handover slip.

The `ready = no` drawer is fine. Every past in it leaves the buffer
full. However many such pasts we find, the audit separates them into
singletons.

`Audit.bridge` and `Audit.blocks` prove the graph and drawer descriptions
agree. `Audit.implication` says the record passes exactly when the result
is discrete: every component is a singleton. We may have kept a very
coarse record and still pass. The singletons belong to the audit result.

## A transfer can tell us where the accountant drew a line

There is another place to look for dits. This time put **account names**
in the drawers. Someone has consolidated our accounts for a report and
lost the chart telling us which names went together. Can we recover it?

Move €40 from bank to cash. Ask whether **any individual reporting
balance** changes. The sum over the whole ledger will tell us nothing.

| Chart | Bucket | Debit | Credit | Net change |
| --- | --- | ---: | ---: | ---: |
| Separate | Cash | 40 | 0 | +40 |
| Separate | Bank | 0 | 40 | −40 |
| Consolidated | Liquid assets | 40 | 40 | 0 |

If the names went to different buckets the debit bucket alone detects
the transfer. If they went to the same bucket we find `[40 // 40]`
there, a perfectly visible gross posting and a zero in the group.

This gives a precise reading to the idea of a **quantified dit**.
Choose any one nonzero amount, even a vector of commodities. Try that
same amount between every pair of names. The transfers that move a net
balance give us exactly the distinctions of the chart. We can recover
the grouping without knowing the bucket labels. With a zero amount we
couldn't recover anything.

[Transfers](src/Pacioli/Transfers.agda) proves more generally that a
proposed chart refines a required one exactly when it preserves every
transfer visible under the required chart (`Compare.refinement`). Ask
of a name which required bucket it belongs to and we have the very same
audit as before (`Compare.audit`).

The reversed pair is a dit too. The chart alone can't say which way
the money went, how much moved or who authorised it. And a chart
partitions names, whereas a posted ledger partitions histories. We can
get all the names right and still lose the order in which two purchases
took place.

## A record can answer every question and fail to reproduce itself

Go back to the four-place buffer. The night shift wants to keep the
number of free places and one extra figure. Whenever the buffer stands
empty, show how many items it has delivered in its whole life. While
it has stock, put zero in that field.

| Past | Saved record | After one more `W` | After one more `R` |
| --- | --- | --- | --- |
| `W` | `(3, 0)` | `(2, 0)` | `(4, 1)` |
| `WWR` | `(3, 0)` | `(2, 0)` | `(4, 2)` |

The first field answers every permission question. We can even
implement `tryWrite` exactly: spend a ticket and clear the second
field, since a successful write never leaves an empty buffer.

Now implement `tryRead`. Both reads must succeed. What value should
the second field have? [FourWrites.AtClose.no-reader](src/Pacioli/Permission.agda)
turns any proposed updater into a contradiction. We could throw out
the extra field and resume on tickets alone. We could also keep enough
information to produce the figure when we need it.

Why didn't the table of all futures protect us? It did. We can say
exactly which reads are permitted. We never put the figure we wanted
to print in the table.

The distinction is useful when designing a checkpoint. Agreement on
the required answers is a condition on **what the record tells us**.
It needn't come with an algorithm for extracting the answers. Even
with such an algorithm, maintaining the *whole record* requires that
equal records stay equal after the same successful step.

The rows of the original table have this last property. To find the
row after a successful `R`, read the old row at all columns beginning
with `R` and strip off that first letter. Everything we can ask then
is something we could already ask now. This is the trick behind
[SameFuture](ACCOUNTS.md#a-report-can-be-exact-and-still-be-a-bad-place-to-restart).

## What must we keep to issue a receipt?

Let's make the extra promise explicit. A customer presents a plan
and a specimen receipt. Will the plan run, leave the buffer empty and
entitle the customer to **that receipt**? An empty buffer can issue
one immediately. Closing doesn't reset the lifetime counters.

Let `print` be any rule that turns the lifetime number of deliveries
into a receipt we can compare with the specimen. At a close, lifetime
deliveries equal lifetime writes. We have already written `h` items.
What are all the figures the printer could ever be asked to print?

```text
    print(h),  print(h + 1),  print(h + 2),  …
```

To get the first, drain the present stock. To get the next, drain it
and send one more item through. For the one after that, send two more
through. We need just one working slot to do this as often as we like.

[Closing](src/Pacioli/Closing.agda) proves `Receipt.closing`. At any
fixed positive capacity, two pasts give the same answers to **all**
closing tests exactly when they have both:

1. the same net balance;
2. the same sequence of possible prints, starting at their respective
   lifetime write counts.

For necessity, take the plan and the receipt that close the first
buffer by draining it. They must also close the second. Subtract the
common plan in the Pacioli group: the opening balances were equal.
Now try all the extra trips through that one slot. The two printers
have to agree at every position.

For sufficiency, equal balances let us replay any legal plan and agree
on whether it closes. Count the writes in that plan. That number is
the position to look up in both sequences, counting from zero. Order
matters for permission. Once we have a legal closing, the number of
writes alone selects the receipt.

Give everyone the same blank receipt and the second condition costs
nothing. Print the delivery number itself and the very first position
recovers `h`. Together with the balance this recovers `t` as well.
`blank` gives exactly group equality; `numbered` gives equality of the
original pair of unsigned amounts.

How much of the difference between those books could we recover with
just one bit of printing ink?

## One bit can keep the books open forever

Stamp a star on the receipt if the number is a power of two: 1, 2,
4, 8, 16, and so on. Leave it blank otherwise. The numbers in the
table are for us. The customer sees only the star or the blank.

| Past | Drain with `R` | Instead close with `RWR` |
| --- | --- | --- |
| `W` | 1 ★ | 2 ★ |
| `WWR` | 2 ★ | 3 |

Both customers get a star if they close now. Let them put one more
item through before asking and only the first gets a star.

Take any two buffers with the same stock but different lifetime write
counts. After a common drain, say the totals are 6 and 7. Send two
more items through. Eight gets a star, nine doesn't.

In general, take a power of two above both counts. Add enough trips to
bring the smaller count to that power. The gap between the counts is
smaller than the power we chose, so the larger count lands strictly
between that power and the next.

`Milestones.separate` computes the number of extra trips. `one-bit`
proves that the star demands **exactly as much information as printing
the entire number**. We have to distinguish every pair of different
gross accounts. We could keep the lifetime write count and the present
stock instead of the two counters. We still don't need a journal.

Take a buffer of capacity **one** and look only when it is **empty**.
Run `WR` any number of times. All these accounts are zero in the group:

```text
    [0 // 0]     [1 // 1]     [2 // 2]     [3 // 3]     …
```

No two can have the same checkpoint. `unbounded` embeds the natural
numbers into any adequate record type, just using these empty states.
We put a bound on the size of the warehouse and a bound on the size of
the receipt. Neither bounds the size of the books.

This is where [Ellerman's defence of single-sided accounts](FOUNDATIONS.md#a-complete-system-can-use-single-sided-accounts)
matters. A signed journal recording `+1` for each write and `−1` for
each read can supply both gross figures. A bookkeeper with two columns
who carries forward only the reduced balance has lost them. The choice
that cost us the receipt was what we carried forward at closing.

Try it with `agda -I src/Pacioli/Closing.agda`:

```agda
FourWrites.probe
FourWrites.AtClose.save FourWrites.wwr
FourReceipts.Stamped.probe FourWrites.w 0
FourReceipts.Stamped.probe FourWrites.wwr 0
FourReceipts.Stamped.probe FourWrites.w 1
FourReceipts.Stamped.probe FourWrites.wwr 1
does (FourReceipts.Stamped.inspect FourWrites.wwr (FourReceipts.Stamped.probe FourWrites.w 1))
```

The first probe is `WW`. The last line presents the first customer's
specimen to the second customer's printer. It returns `false`.

There is a short consequence on paper. **A fixed finite set of record
values suffices exactly when the sequence of prints eventually repeats
with a fixed period.** With only finitely many values, two empty states
with different counts must get the same one. By `closing` their entire
tails of prints agree. The distance between those counts is a period
from then on.

Conversely, store the balance and the position in the initial stretch
or the repeating cycle. Each write advances the position. A read leaves
it alone. A stamp on every tenth delivery is cheap. A stamp on deliveries
1, 2, 4, 8, … gets rarer and rarer and costs us an unbounded counter.

## What if we could change the opening?

Two shops open with €100 each. One pays €70 and receives €70. The
other receives €70 and pays €70. They close with the same money and
can honour exactly the same future bills. Even their gross accounts
agree. Why did we need a [theory of solvency](TIME.md#a-zero-term-can-refuse-a-payment)
that distinguishes these two days?

Because we let the auditor ask **could you have opened with €50?**
The first shop needed €70 at opening. The second could have opened
empty. The buffer tests took the past as accomplished. This auditor
gets to replay it from a different starting point.

Let the auditor ask again after tomorrow's business, still counting
from the original opening. Now we have to keep both the least opening
and what we would have had left from that opening. Here too we know
how to write a separating program: [one more withdrawal suffices](ACCOUNTS.md#one-more-withdrawal-suffices).

## We can promise to remember or promise to forget

Think of the circular words in [Inventory is a homotopy](HOMOTOPY.md#to-keep-asking-a-circular-question-we-must-remember-the-cut).
On a circle `ab` and `ba` agree. Append `ab` tomorrow and we have
`abab` and `baab`. No rotation makes those agree.

Suppose we promise **to answer** the circular question tomorrow. This
is a lower bound on information. In fact we have to keep the whole
forward word, including where we cut it. Suppose instead we promise
**to forget** where the cut was, once and for all. This is an upper
bound. If we also want to carry on posting we must allow every
permutation. The most we can retain is a bag.

Both demands make sense. They are incompatible. Before arguing about
whether a ledger should keep more detail, ask which way the promise
runs. Stephen Chong's [bounded release](https://people.seas.harvard.edu/~chong/pubs/csf10_required_release.pdf)
(§IV.C) likewise puts lower and upper bounds on information an observer
learns. Our question concerns what a successor must inherit. A firm
may need to retain a distinction it has no business publishing.

There is another direction to watch. A permission tells us what we
**could** do. What became of the obligation we actually accepted?
The two crews in [The books can balance forever](TIME.md) hand over
identical full buffers after every shift. One delivers every item in
turn. The other never delivers anything.

There too we found a use for one bit: did we open empty or deliver
something this shift? For a FIFO custodian, every debt settles exactly
when that light comes on again and again. Here we are *reading* a bit
per shift over a whole history. In the receipt problem we must be able
to *produce* a bit after any proposed continuation from one saved state.
There is no reason for those two jobs to cost the same.

## A purchase can change its job in the books

Return to [the January purchase](FOUNDATIONS.md#a-sale-needs-two-readings)
of one ETH for €1,000. While we hold it we need to know where it stands
in the queue. Sell one ETH for €2,500 in June and the purchase leaves
the queue. May we forget it?

If we only want cumulative realized gain, and the rates and matches
are final, we can add 16,300 SEK to a running total. If someone changes
January's rate from 11.20 to 11.30 SEK per euro, we have to take 100 SEK
back out. We need to know how much of the cost we charged to January.

Here is a possible set of books for the *sold* lots. Give every rate
date an account. Post the euro proceeds to the disposal date and the
euro cost on the other side to the acquisition date. For this sale:

```text
    10 January     [    0 // 1000 ]      at 11.20     −11,200 SEK
    12 June        [ 2500 //    0 ]      at 11.00     +27,500 SEK
```

This is an auxiliary calculation on the matches. We haven't sold the
ETH a second time. Add up the signed balances times their rates and we
get the realized gain. We can combine all the matches for a date before
we know what its final rate will be.

We can run the argument backwards, too. Suppose we promise just the
total, under **any complete table of independently variable rates**.
Ask for it twice, raising one date's rate by one öre per euro the
second time. The change in öre is exactly that date's signed balance
in euros. So anyone who can keep that promise can tell us every one of
the balances. The rate correction does the job of a burst of writes.

That's a pencil-and-paper argument about totals. The actual
[FIFO interpreter](src/Pacioli/FIFO.agda) asks for observations and
can report a missing date. Compare doing nothing with buying and
selling at the same price on the same day. **Every date has a zero net
balance in both books.** Try this in `agda -I src/Books/Trades.agda`:

```agda
report rates []
report rates (buy "2025-03-15" 1500 ∷ sell "2025-03-15" 1500 ∷ [])
```

The first book reports zero. The second asks for the missing March
rate. If we promise to name missing evidence, a record of just the
net balances by date has failed its audit.

We can say on paper exactly how to repair it for `totalGain` on a
fixed list of matches. Keep one more thing: **the distinct dates in
order of first request**. Scan that list for the first missing rate.
If we reach the end, value the dated balances. This works because the
matches determine the order of requests before we see any quotes.

Why must we retain the order? Start with no quotes and ask for the
total. Supply the missing quote it names and ask again. Repeat
until we get a number. We have read the entire list out of the error
messages. For the [sale that spans two purchases](src/Books/Trades.agda),
try `missingRates (λ _ → nothing) split`:

| Order of first request | Date | Change in total if we raise just this rate by 1 öre per euro |
| ---: | --- | ---: |
| 1 | 10 January | −2,000 öre |
| 2 | 12 June | +5,200 öre |
| 3 | 15 March | −3,000 öre |

June comes before March. We price the sale of the January lot before
we turn to the second lot. The successful answers recover the amounts.
The failures recover the order. Together they tell us what to keep for
this one calculation under all snapshots. They won't reproduce an
itemised statement or tell us which lot to sell next.

So one purchase can have a place in a queue, then a share in a dated
balance, then a contribution to a single number. We might still owe
someone the original trade confirmation and the particular quote we
used when we filed. Those duties can outlive all three calculations.

## What should we leave open?

In chapter 15 of *After Virtue*, Alasdair MacIntyre describes an
adequate sense of tradition as manifesting itself in “a grasp of those
future possibilities which the past has made available to the present”
(3rd ed., p. 223). A few pages earlier he writes of the debts and
obligations we inherit (p. 220), and of how we ask for, give and compare
accounts of our conduct (p. 218).

The night shift inherits both the space to accept three more items and
the obligation to deliver the one already there. If it disputes our
figure, we can open the books together. The reconciliation will itself
be a new event in our common history.

Sometimes we find a distinction we once knew and erased. Sometimes
we never had the evidence. In [the failed handoff](CUSTODY.md#a-failed-handoff-leaves-two-witnesses)
the reader can still offer `abcd` and the writer can already exhibit
`ab`. No refinement of the reader's count alone can stand in for what
the other party saw. [The write that sent nothing](RETRY.md#the-cursor-records-what-we-can-certify)
gives the sender a perfect memory and derives exactly which deliveries
it can certify. A better account may require another witness.

There is a limit even to a perfect solution to our table problem.
We supplied the columns. A living tradition can change its mind about
which questions matter. The figures that let us calculate equity may
leave us no way to settle [who was entitled to it](ACCOUNTS.md#where-the-money-comes-from).

That gives us two different decisions at closing time. What must we
carry forward to honour the promises we have made? And what evidence
should we keep so that someone can challenge those promises? The
smallest adequate handover slip answers the first question. It gives
us no authority to burn the journal.
