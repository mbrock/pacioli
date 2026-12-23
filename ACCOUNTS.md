# What are we allowed to forget?

An allocator lends out two pages, A and B. By the end of the job it has
recorded two returns. The books close at zero.

```text
    lend A     lend B     return A     return A
```

Two calls to allocate, two calls to free. The arithmetic is right. We
returned A twice and lost B. We kept the wrong books.

This is the case for an **account system** alongside a type system. When
we declare an account, we undertake to keep certain things distinct over
time. We should be able to say what those distinctions are, who may move
something across them, and when we may finally forget them.

There is a practical way to start designing such a language. Write down
two histories the proposed accounts cannot tell apart. Then try to make
the difference matter.

## The chart is a hypothesis about what matters

Give A and B separate accounts. The double return now leaves one account
at −1 and the other at +1. Their sum is still zero. Add a rule that you
can only return a page currently on loan and the second return of A fails
at the time of the attempt. Each choice buys us something different:

1. Counting calls told us whether there were as many returns as loans.
2. Naming pages let us attribute the discrepancy.
3. A rule about admissible returns let us prevent it.

What if each page comes back once, but from the wrong borrower? We can
keep accounts by page and by borrower and still miss the error.
[The geometry of missing information](GEOMETRY.md) shows how to detect
that gap in the reports before we lend a single page.

Even naming the borrower and the page together may be too coarse.
Suppose we take A back, lend it to the same borrower again, and receive
a late duplicate of the first return. The page really is on loan to
this borrower. Which loan did the caller settle? We may need to name
the **occasion** as well as the object. A fresh loan number changes
what the books can express.

This is a useful reading of the old idea that a transaction is a
*quantified distinction*. Move €40 from bank to cash. The household sees
no net flow across its boundary. The bank account and the cash drawer each
have something to say about it. If we consolidate them as liquid assets,
the transfer disappears from the net change. Try to pay €40 at a stall
that takes only cash and the distinction matters again.

In [Ellerman's vocabulary](https://doi.org/10.30538/oms2025.0250) (§2), a
*dit* is a pair of things a partition separates. There are two partitions
at work here. A reporting classification groups **accounts**. A report
groups **histories** that give the same answer. The second is where we can
test the first. A transfer has an amount, direction and date; a dit alone
has none of that structure. Yet we can [recover the grouping](DISTINCTIONS.md#a-transfer-can-tell-us-where-the-accountant-drew-a-line)
by trying the same €40 transfer between every pair of names. A reporting
balance moves exactly when the classification separates the two names.

For a question about history, the test is partition refinement. Every pair
the question separates must also be separated by the record. Take the two
return sequences `A, B` and `A, A` after the same loans. They form a dit
of “did every borrower return the right page?” and an indistinction of
“how many returns were recorded?” We have a witness against the design.

## A report can be exact and still be a bad place to restart

Imagine shutting down the program tonight. Before quitting, it saves all
gross debits and credits per account and commodity, plus the exact realized
gain to date. Tomorrow it will have this file and the new trades. Can it
carry on?

| | First purchase | Second purchase | Spent | Held | Gain so far |
| --- | ---: | ---: | ---: | ---: | ---: |
| History A | 1 ETH at €1,000 | 1 ETH at €1,500 | €2,500 | 2 ETH | 0 |
| History B | 1 ETH at €1,500 | 1 ETH at €1,000 | €2,500 | 2 ETH | 0 |

Tomorrow sell one ETH for €2,500. Fix the rate at 11 SEK per euro throughout
so nobody can blame the market data. FIFO gives **16,500 SEK** in A and
**11,000 SEK** in B. The two files were identical. The incoming event was
identical. What could the program possibly do?

The [earlier impossibility result](FOUNDATIONS.md#completeness-is-relative-to-a-question)
said that the ledger alone cannot tell us today's gain. Here we gave the
program today's gain for free. [The new proof](src/Books/TradeChecks.agda),
`cannot-resume`, shows why that repair fails. What went missing was a
distinction **no answer we asked for yesterday exposed**.

There is a clean limit to how far any such repair can go. Fix a question
$Q$ on finite histories. Count refusal or missing evidence as an answer if
we care about it. Identify histories precisely when every common continuation
gives the same answer:

$$
h \sim_Q k \quad\Longleftrightarrow\quad
  \forall u,\; Q(h \mathbin{++} u) = Q(k \mathbin{++} u).
$$

[Pacioli.Adequacy](src/Pacioli/Adequacy.agda) checks three small facts:

* `answers`: choose the empty continuation to recover agreement today.
* `stable`: append the same events to both histories and they still agree
  about all futures. Any new test was already a test with a longer prefix.
* `coarsest`: any identification that answers today's question and survives
  appending events implies this one. Append the test, then ask the question.

This is the Myhill–Nerode idea with a report in place of a yes/no answer.
It gives a lower bound on what a running system must distinguish. It gives
neither a finite data structure nor an algorithm for deciding equivalence.

In particular, **the FIFO queue is not automatically the minimal record**.
Two adjacent purchases at the same price on the same day can be merged for
the numerical gain in our fee-free example. A request for the original
trade receipts separates them. Conversely, two traders with empty queues
can have different realized gains. To continue a cumulative calculation at
fixed rates we would also carry the running gain. Allow corrections to old
rates and we may need to reopen the calculation of already sold lots.
What counts as a future event belongs in the specification.

## One more withdrawal suffices

Here is a question for which we can find the exact record. Given a cash
register, how much did we need in the till at opening to honour every
payment? Allow any finite sequence of receipts and payments tomorrow.
We will ask the question again, still counting from the original opening.

| Today | Least opening | Left from that opening | Least opening if we pay 7 tomorrow |
| --- | ---: | ---: | ---: |
| Pay 4, receive 7 | 4 | 7 | 4 |
| Pay 4, receive 2 | 4 | 2 | 9 |
| Receive 1, pay 5, receive 7 | 4 | 7 | 4 |

Saving 4 alone fails. Save **what we needed and what it left us**.
The first and third histories leave 7. Any extra money at opening will
still be there too. No future sequence of payments and receipts can
separate these two histories by this test, even though their turnover
differs.

Conversely, if two histories need different amounts, ask the question
now. If they need the same amount but leave different sums, withdraw the
larger sum tomorrow. One opening requirement stays put. The other rises
by the shortfall. **Whenever any continuation distinguishes two histories,
at most one more payment will do.**

[Liquidity.same-future](src/Pacioli/Solvency.agda) proves both directions.
The pair, written `[left // needed]`, is a *solvency profile*. It makes
exactly the distinctions `SameFuture` makes. This is minimality of
information. We could equally well store the net change and the least
opening, or encode both numbers in one.

The pair looks like a T-term. [What happens when we compose two of
them?](TIME.md#a-zero-term-can-refuse-a-payment) A zero-term can still
ask us to show that we have money in the till.

## The banker and the bookkeeper

Our [ring buffer](src/Pacioli/RingBuffer.agda) has two limits to enforce.
Let $h$ count enqueues, $t$ count dequeues and $N$ be capacity. Look at
the signed readings before truncating anything:

$$
\underbrace{h-t}_{\text{occupied}} +
  \underbrace{(t+N)-h}_{\text{free}} = N.
$$

The capacity offset matters. Reversing `[h // t]` alone gives negative
occupancy. Free space reads the **other** account `[h // t + N]` from the
credit side.

At capacity four, set $h=5$ and $t=0$. The identity still holds: 5 + (−1)
= 4. The books agree and the writer has overrun the buffer.
The banker must insist on $t\le h\le t+N$. In Agda the operations on
`Verified` demand evidence of room or an item, and preserve these bounds.
`balanceSheet` uses safety because its natural-number differences truncate:
five plus zero would fail the check. The module models counts, not the
stored bytes or concurrent access.

Now compare three ways of forgetting the path at capacity four:

| Record | Histories it merges | Question that separates them |
| --- | --- | --- |
| Two indices modulo four | Empty `(0,0)` and full `(4,0)` | May I write? |
| Reduced T-term | `(0,0)` and `(4,4)` | How many items passed through? |
| Gross counters | Enqueue A then B, or B then A | What will I read next? |

Wrapped indices and reduction forget different things. Occupancy alone
suffices to decide which sequences of reads and writes fit. We can also
go backwards. [What the past makes possible](DISTINCTIONS.md) recovers
occupancy from any record that lets us keep trying writes, then shows
how a one-bit receipt can force us to retain both gross figures.

For returning bytes, even unreduced counters are inadequate. **Keeping
the pair is already a decision to forget.** The distinction between a
T-term and its group element is only one step in a longer journey from
events to reports.

Consider a different implementation, a contiguous four-byte buffer. Write
`abcd`, then consume `ab`. There are two dead bytes, two live bytes, and
no writable suffix. Compact `cd` to the front. Now the same two live bytes
leave room to append two more. [LinearBuffer](src/Pacioli/LinearBuffer.agda)
checks this example separately from the ring. Compaction preserves the
unread sequence but changes whether we can append without moving it.
To preserve lifetime counts as well, carry
the settled `[2 // 2]` in a base counter. A closing operation deserves a
list of exactly which observations it preserves.

[The buffer as custodian](CUSTODY.md) follows this example into Zig's
standard library. What happens when a writer has received two bytes and
the reader still thinks it owes all four?

## Where the money comes from

Start with transfers among asset accounts. Every generator adds here what
it takes away there. At fixed common prices, any sequence of these transfers
preserves the value of the estate. Now the wheat grows. No rearrangement
of yesterday's wheat between barns can account for the extra bushels.

This is the precise sense in which a gain can have **no preimage**. Name
the language of allowed events and the interpretation first. If every
generator maps into the kernel of change in net assets, so does every
composite. A change outside that kernel needs a different generator or a
different interpretation. Our full journal language can already debit
inventory and credit growth. What it cannot supply is the harvest.

There is no missing slot in the algebra of row totals. With at least one
unrestricted account, summing signed rows is onto: put the desired total
in that account. Its cokernel is zero. Equity enters when we say whose
estate, which assets, which obligations, which prices and which dates.
Likewise the identity $E=A-L$ gives a residual amount. It says nothing
about **who is entitled to the residual**.

Here the question of imputation begins. Suppose two arrangements use the
same workshop, tools and labour. In one the workers receive a fixed wage
and the suppliers of capital take the residual. In the other the workers
rent the tools for a fixed sum and take the residual themselves. We can
write balanced books for either. A language that hardwires the first
arrangement into the meaning of *equity* would make it needlessly hard to
ask how they differ. An account can make an attribution inspectable. The
trial balance cannot justify it.

## A language experiment

“Types prevent; accounts witness” is a provocation. Our own type checker
both prevents an unbalanced posting and constructs a witness of balance.
The useful design question is **where should a commitment be discharged?**

Return to the allocator. Give each loan a name, an issuing scope and a
borrower. Let a borrower return it or transfer it to another scope that
accepts it. At scope exit require a receipt for every loan or a named
successor for every outstanding obligation. An aggregate zero is too weak.
An unexplained write-off is too convenient. A legitimate loss should have
its own event, authority and evidence.

An implementation might prove some obligations before execution, guard
others when a request arrives, and reconcile still others afterward. An
audit can discover a double return; it cannot undo the intervening use of
the page. A reversal in the group is cheap. Restitution in the world may
be impossible.

That is the ambition behind “illegal to forget the paths.” For every
proposed summary, name the questions, try to separate two histories with
one more event, and say where the witnesses live when the summary cannot
carry them. Sometimes the honest answer is a single counter. Sometimes it
is a journal.
