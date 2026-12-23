# The geometry of missing information

Ada returns page A. Ben returns page B.

The allocator checks the borrowers. Each borrowed one page and returned
one. It checks the pages. Each went out once and came back once. The
books say nobody owes anything. Both pages are back in the pool.

On Monday both returns were right. **On Tuesday both were wrong.**

| | Monday | Tuesday |
| --- | --- | --- |
| Issue | Ada gets A, Ben gets B | Ada gets B, Ben gets A |
| Return | Ada returns A, Ben returns B | Ada returns A, Ben returns B |

Suppose only the borrower may return a page, and we have recorded no
exchange between the borrowers. On Tuesday we should have stopped at
Ada's return. At that instant Ada really did owe a page, and A really
was out on loan. We checked two true propositions.

In [What are we allowed to forget?](ACCOUNTS.md) we caught a double
return by giving each page its own account. This time we kept the page
accounts. We even kept a second set of books by borrower. We lost the
**pairing**.

How could we discover that mistake in the design of the accounts,
before anybody had borrowed a page? And if the two reports are already
being kept, how much more do we have to remember?

The loan books have five accounts. Each report has three lines. Those
are exactly the dimensions of our [financial statements](STATEMENTS.md),
where we can recover all five balances. What did the accountant get
right that the allocator missed?

## Four doubtful balances, one missing number

Give each possible loan an account. Debit `Ada:A` when Ada borrows A,
credit it when she returns A. The other side goes to `pool`, a
credit-normal account for the total out on loan. Here are Tuesday's
four loan balances after the returns:

| | A | B | By borrower |
| --- | ---: | ---: | ---: |
| Ada | −1 | +1 | 0 |
| Ben | +1 | −1 | 0 |
| By page | 0 | 0 | |

The negative amount says we accepted a return against a loan we never
made. The positive amount beside it says which loan is still open.
Both disappear when we add across the row. They disappear again, with
different partners, when we add down the columns.

Monday ends with four zeroes. Even if we keep both the debit and credit
columns of each **report**, we get the following on both days:

| By borrower | Debits // credits | By page | Debits // credits |
| --- | ---: | --- | ---: |
| Ada | `1 // 1` | A | `1 // 1` |
| Ben | `1 // 1` | B | `1 // 1` |
| Pool | `2 // 2` | Pool | `2 // 2` |

Go back to the instant after issue. Both people owe one page. Both
pages are out. Ask for just one more number: how much is on `Ada:A`?
Call it $x$. Subtraction fills in the entire table.

| | A | B | By borrower |
| --- | ---: | ---: | ---: |
| Ada | $x$ | $1-x$ | 1 |
| Ben | $1-x$ | $x$ | 1 |
| By page | 1 | 1 | |

Monday has $x=1$. Tuesday has $x=0$. **One account settles all four
questions.** Any corner would do. Keeping the pool a third time would
do no good at all.

There is a small trap here. Try $x=2$. We get two negative balances.
This is a perfectly good solution of the accounting equations and an
impossible issue of these two pages. For the two actual issues, a bit
would suffice. For unrestricted signed balances, the missing number
can be any integer. We'll keep the two problems separate throughout.

## An audit can write the counterexample

[Books.Pairing](src/Books/Pairing.agda) declares the two reports in
the [journal language](README.md#keep-books-in-agda). The first groups
the four loans by row, the second by column. Both give `pool` its own
line. This is all we have to give the auditor:

```agda
module Loans = CrossCheck byPerson byPage
```

Run `agda -I src/Books/Pairing.agda` and ask:

```agda
Loans.ambiguous
Loans.recommended
Loans.explain "Ada:A" "page"
Loans.explain "pool" "page"
```

The first answer names all four loans. The second names just `Ada:A`.
The third prints a daybook. With the spacing shortened:

```text
test  Hidden movement
  dr  Ada:A    1 page
  cr  Ada:B    1 page
test  Hidden movement
  dr  Ben:B    1 page
  cr  Ben:A    1 page
```

This is **Monday's issue less Tuesday's**. In the borrower report each
entry is an internal transfer. In the page report the first transfer
shows up and the second undoes it. Compare the completed journal with
an empty one. Both reports give the same net balances. The balance on
`Ada:A` is +1 instead of zero.

The fourth query says the two reports determine the pool. These two
kinds of answer are the alternatives in
[`CrossCheck.audit`](src/Pacioli/CrossCheck.agda):

```agda
audit : ∀ a u → Determined a u ⊎ Counterexample a u
```

On one branch we get a proof about **every two journals** with the same
net reports. On the other we get a journal, proofs that both reports
read it as zero and a proof that the requested balance reads +1 in its
own normal convention. `explain` just prints the result. The program
knows nothing about the Monday and Tuesday stories.

The generated test can be appended to any books without changing the
two final net reports. It needn't preserve turnover, the order of lines
or the reports at intermediate times. The two hand-written histories
exhibit a stronger coincidence of turnover. Neither test assumes the
allocator would *allow* every entry the bookkeeper knows how to write.

## Every single transfer passes the test

Here is a tempting argument that we have kept enough information.
Give me any two of the five original accounts. I can always tell them
apart by asking where they go on the two reports.

| Account | By borrower | By page |
| --- | --- | --- |
| `Ada:A` | Ada | A |
| `Ada:B` | Ada | B |
| `Ben:A` | Ben | A |
| `Ben:B` | Ben | B |
| `pool` | Pool | Pool |

No pair of destinations occurs twice. By the [elementary transfer
test](DISTINCTIONS.md#a-transfer-can-tell-us-where-the-accountant-drew-a-line),
every nonzero transfer between distinct accounts shows up in at least
one report. How can there be a hidden transaction?

The test is right. What fails is the inference from a transfer to a
**sum** of transfers. Our generated journal contains two transfers, each
plainly visible. Their effects cancel in both reports.

There are two ways of combining partitions here. We can write the two
labels on **each posting**, then add up by pairs of labels. Or we can
add up by the first label, add up by the second label, then keep the two
answers. In the first case we have the cells of the table. In the second
we have the margins. Giving every cell a distinct address does nothing
to recover its contents from the margins.

## Put the accounts on the edges

Make a dot for each line of the first report and another dot for each
line of the second. Draw one edge for each **original account**, joining
its two destinations. Even the two dots marked Pool are distinct.

```text
             Ada:A
       Ada ───────── A             Pool
        │            │               │
  Ada:B │            │ Ben:A         │ pool
        │            │               │
        B ───────── Ben            Pool
             Ben:B
```

The dots alternate between the two reports as we walk round the square.
The edges carry the amounts. A dot sees the sum on the edges touching
it. This is a *bipartite multigraph*: there are two kinds of dot and
two different accounts may join the same two dots. Keep both edges if
that happens. The space between them is already a cycle.

Two quite different questions about the reports now have short answers.
Take two groupings of the same nonempty finite chart, with at least one
commodity. Work with all balanced books at **net amounts**. We keep the
totals on the report lines, not the registers of individual postings.

| Question | Exactly when |
| --- | --- |
| Do the reports together determine every original balance? | There is no cycle. |
| Can *any* two separately balanced reports come from one book? | The graph is connected. |
| Can we use the reports as independent coordinates for the book? | The graph is a tree. |

The first question asks for **at most one** solution. The second asks
for **at least one**. The loan graph fails both tests. The square lets
the pairing vary. The separate pool prevents us from choosing the two
reports independently. These failures have different remedies.

### A cycle gives a transaction

Pick an edge. Cover it with your finger. Can we still get from one of
its endpoints to the other? If so, put +1 on the covered edge and go
round the other way, putting −1, +1, −1 and so on along the route.
Every dot sees zero. On our square this gives exactly the four lines
the auditor printed.

The construction works for any amount, including a vector of amounts.
Orient the edges from the first report to the second. For a row $f$
of account balances, form its **boundary**:

$$
    \partial f = (Qf, -Rf).
$$

$Q$ and $R$ add up the two reports. Use one common reading for all
accounts here. The minus sign on the second copy is for the calculation;
it says nothing about whether a particular line is debit- or credit-normal.

Sending an amount along a walk adds it on edges traversed forwards and
reverses it on edges traversed backwards. The boundary records just the
amount at the start and its opposite at the end. Every intermediate
visit cancels. Send the amount on the covered edge and subtract the
shipment along the detour. The boundaries are identical, so their
difference vanishes. The detour never used the covered edge: the full
amount is still there.

Why does this give a *balanced* transaction on the original chart?
Every line of its first report has equal debits and credits. Adding up
the lines gives exactly the original trial totals. `Incidence.On.Circuit`
supplies the change and `Geometry.Balances.Hidden` packages it as an
`Accounting.Tx`.

### A cut gives a formula

Cover the edge again. This time suppose there is no detour. The two
ends now belong to different pieces. Add up the boundary on the piece
containing the first end.

Every other edge has either both ends inside that piece, contributing
once with each sign, or both ends outside. The covered edge contributes
once, positively. **The sum is the missing account.**

This is a local test. A cycle at the other end of the chart needn't
stop us reading this particular balance. `Incidence.On.cut` proves the
formula. `Geometry.Balances.Probe.local` proves the converse using a
nonzero test amount. With no commodities there would be nothing to
measure a difference in.

What if we already know some balances separately? Subtract their
contributions from the two reports and put those edges aside. We call
them *pinned*. Exactly the same detour-or-cut test works on what remains.
For a proof of uniqueness, compare two candidate books. Their difference
is zero on the pins and has zero boundary. The cut formula reads zero
on every remaining edge without a detour.

## What the two reports have in common

Suppose the borrower report says Ada and Ben each owe one page, with
two out of the pool. The page report says nothing is out. Both reports
balance. They cannot describe the same loans.

```agda
does (Loans.compatible? (People.project straight) [])
```

The answer is `false`. The total on the square is two on one report and
zero on the other. The pool shows the opposite discrepancy. Checking
only the grand total lets the two discrepancies cancel.

Each connected piece, or **component**, gives a subtotal that either
report can produce on its own. Every account in the piece is counted
once on each side. Conversely:

> Two balanced net reports describe at least one common book if and
> only if the two subtotals agree on every component.

Here is how to make that book. Choose one dot in each component as its
root. Put the first report and the negative of the second on the dots.
Send the figure on each dot along a path to its root. The resulting
edge balances have exactly the requested boundary, except we have
subtracted the whole component's sum at its root. That sum is zero by
the subtotal test. We are done.

There is no averaging or division in this argument. If we started with
whole pages, we end with whole pages, possibly negative. In a book with
several commodities the same paths carry all the commodities separately.
[`Incidence.On.Solve`](src/Pacioli/Incidence.agda) does this routing.
[`Geometry.Balances.compatibility`](src/Pacioli/Geometry.agda) proves
both directions. `join?` returns a book and the two projection proofs,
or a proof that no book fits.

With one component there is only the grand total to check. Both sides
already balance. Conversely, if we can choose the reports independently,
try a transfer between two lines on the left and leave the right blank.
The lines have to be in the same component or the transfer would change
two component totals. Repeat on the right. Any one original account
joins the two sides. This last step explains the nonempty chart in
`Probe.independence`.

### Even a yes-or-no question goes through the components

Ask a question that either report can answer **alone**. For instance,
“is the pool balance positive?” Must the component balances suffice?
It isn't obvious that adding up lines will find everything two reports
have in common. The question needn't respect addition.

Take two detailed books with the same component balances. Make a third
book using the borrower report of the first and the page report of the
second. The subtotal test says we can.

```text
    first book                            second book
         │                                     │
         │ same borrowers          same pages  │
         └────────────── third book ───────────┘
```

The first and third books must give the same answer because the
borrower report suffices. The third and second must agree because the
page report suffices. So the first and second agree. Conversely, either
report can produce every component balance by addition.

`Balances.Question.intersection` proves this for an arbitrary answer
type. It distinguishes the information available **from either report**
from the information available **with both reports in hand**. For a
connected graph, the only question about balanced books that both sides
can answer independently is one with a constant answer. Together they
might tell us everything.

## The smallest receipt

The auditor processes the accounts in reverse chart order. Start with
the dots and no edges. When an account joins two previously separate
pieces, keep its edge. When its endpoints are already connected, write
its name on the receipt instead. In the loan example, `Ada:A` comes
last in this process. Its three neighbours have already supplied a
route. The pool edge joins two separate dots and stays in the graph.

The kept edges form a **spanning forest**. They connect everything
that was connected before, with no cycle left. If there are $n$ accounts,
$v$ report lines in total and $c$ components, we began with $v$ pieces
and ended with $c$. Each kept edge made exactly one merger. We kept
$v-c$ edges. The receipt contains

$$
    n-v+c
$$

**individual account balances**, each with all its commodities. For the
loans that is 5 − 6 + 2 = 1. A different order can select a different
corner. It cannot improve the count. Any successful selection must leave
a forest, and deleting edges cannot reduce the number of components.
The remaining forest can have at most $v-c$ edges.

[`Forest.scan`](src/Pacioli/Forest.agda) returns the paths, the component
names and a proof of the count. `Forest.Survey.forest` and `minimal`
prove the graph bounds. `Balances.complete` and `Probe.minimum` turn
them into statements about what can be recovered from books. We are
comparing choices of individual accounts. We haven't ruled out encoding
a tuple of integers in a string or a single large number.

### Every figure on this receipt is free

Start with any compatible pair of net reports. Write **whatever amounts
you like** on the selected accounts. Subtract their contributions from
the reports. Each selected account has both ends in one component, so
the subtotal test still passes. Its ends are still connected by the
forest. Route the residue along the forest and put back the selected
accounts. The cut argument makes the result unique.

For fixed reports the mathematician calls the set of possible detailed
books a *fibre*. We have just given that set coordinates. In
`Balances.Fibre`, `fits` checks both reports, `reads-back` gets the
supplied receipt back, and `recovers` gets an original book back from
its own receipt, all at net amounts.

Try varying the one coordinate while holding Monday's two reports fixed:

```agda
withReceipt (+ 0) "Ben:A"
withReceipt (+ 1) "Ben:A"
withReceipt (+ 2) "Ada:B"
```

The results are +1, 0 and −1. Or take the two *empty* reports and give
the solver just the receipt from the end of Tuesday:

```agda
Returned.restore (Loans.save wrong) "Ben:A" "page"
```

It recovers +1. The receipt contains only the −1 at `Ada:A`.
`CrossCheck.From` requires evidence of compatibility before it exposes
`restore`. It returns balances in the original accounts' normal readings.
The working columns used to route a solution would make a poor history
of how those balances arose.

### The missing information is first homology

In [Inventory is a homotopy](HOMOTOPY.md#a-walk-can-post-zero-without-contracting)
we put a whole alphabet of loops at one vertex. Here we have a graph
with many vertices. Its edges are still things on which we can count
forward and backward travel. Now a single edge usually has a boundary.

With one commodity, integer amounts on edges form the group of
one-chains. The changes both reports miss are exactly the kernel of
$\partial$, the cycles. There are no filled faces in this graph, so
there are no boundaries of faces to divide out. That kernel is the
first integral homology group. The square is a hole. If we filled it
in, we would be declaring the two pairings equivalent.

To see a basis, give both reports zero and put one unit on one selected
account, zero on the rest of the receipt. Reconstruct. Repeat for every
selected account. Any invisible change is the sum of these changes
weighted by its own receipt: both sides have zero boundary and agree on
the receipt, which proves equality. Each basis change is independent
because its own receipt coordinate reads it back.

In the language of reports, write $D$ for the group of detailed balanced
books, $X$ and $Y$ for the two report groups and $C$ for the common
component report. A pair belongs to the **pullback** $X\times_C Y$ when
its two readings in $C$ agree. The calculation says, for one commodity,

$$
   D \cong (X\times_C Y) \times \mathbb Z^{n-v+c}.
$$

The forward map just reports twice and reads the selected balances.
All three operations add. The routing argument gives the inverse, so
it too respects addition. The component test and the invisible changes
belong to the two reports. Choosing *which* accounts to put on the
receipt chooses coordinates. The Agda proofs give the maps and their
round trips on Pacioli balances; the homology and pullback terminology
is an interpretation of those proofs.

## Why the financial statements work

Here is the [company at year end](CLOSING.md#the-two-reports-give-coordinates-for-the-books).
The five original accounts are the edges. As before, both reports read
the same book, including the opening entry, before the close.

| Balance sheet | Edge | Income statement |
| --- | --- | --- |
| Bank | Bank | Profit |
| Loan | Loan | Profit |
| Equity | Retained earnings | Profit |
| Equity | Revenue | Revenue |
| Equity | Expenses | Expenses |

Six dots, five edges, one component. A tree. Compare the loan graph.
Each three-line report has room for two independent figures because
its third line must balance the other two. The company uses all four
figures. The allocator spends one of the four telling us a second time
how many pages are out. That gives us a useful cross-check, at the cost
of the pairing.

The central edge, retained earnings, joins the two groups that hide it.
Cover that edge. The equity side of the cut contains equity on the left
and revenue and expenses on the right. Read everything debit-positive
before subtracting sides:

```text
    equity − (revenue + expenses) = −167 − (−120 + 13) = −60
```

The credit-normal reading is +€60. This is the familiar **equity less
profit**, now obtained by the same rule that tells the allocator whether
the pool can be read. In `Books.Pairing.Company`, `Year` takes the two
hand-written summaries from the closing chapter. Neither summary gives
retained earnings separately.

```agda
Company.Roles.recommended
Company.Year.restore Company.empty "retained" "EUR"
Company.Detailed.recommended
```

The first receipt is empty. The second query returns +60. The last
query still uses the same financial statements. This time we ask for
the [eight accounts](src/Books/YearEnd.agda) *before* we grouped them
into five. The answer is **consulting, sales and fees**.

Consulting, sales and returns all join Equity to Revenue. Three parallel
edges leave two numbers to keep. Fees and shipping both join Equity to
Expenses. Keep one of them. Given consulting of €100 and sales of €25,
net revenue of €120 leaves a €5 refund. Given fees of €3, expenses of
€13 leave €10 for shipping. The receipt has grown by three balances
without changing a figure on either statement.

The [closing problem](CLOSING.md#can-we-derive-the-income-statement)
asked for more than a tree. It required the income statement to vanish
when we closed to particular carriers. The graph here needs no choice
of carriers at all. It answers the prior question: what could we recover
if these were the only two pieces of paper we had?

## Repair the loan books without adding a line

Suppose we can change the reports. Keep the borrower report. On the
second sheet, **stop reporting B**. Give each borrower of A a separate
line instead. What goes on the third line? Use the same trick as the
[income statement](STATEMENTS.md#we-can-read-profit-with-the-income-accounts-covered-up).
Count A by putting everything *except* A in one credit-normal account.

```agda
pageA : Report loans
pageA = by do
  group "Ada:A" DB [ "Ada:A" ]
  group "Ben:A" DB [ "Ben:A" ]
  group "A out" CB ("pool" ∷ "Ada:B" ∷ "Ben:B" ∷ [])
  end
```

The third line reads total loans less loans of B. Its trial balance
says this is exactly the sum of the first two. The old square and the
separate pool have become a single tree:

```text
             Ada:B           Ben:B
     Ada ─────────── A out ─────────── Ben
      │                │                │
Ada:A │           pool │          Ben:A │
      │                │                │
    Ada:A             Pool            Ben:A
```

On Tuesday afternoon the borrower report is clear. The new report
shows −1 against Ada and +1 against Ben. So how many loans of **B**
are open against Ada? All her loans less her loans of A: 0 − (−1) = 1.

```agda
Repaired.recommended
Tuesday.restore (Repaired.save []) "Ada:B" "page"
```

Agda gets an empty receipt and +1. We can recover every old net figure
from the new pair of reports. We have given up something: the second
sheet can no longer tell us on its own how many pages are out. If the
two sheets travel together, this may be a good trade. If two custodians
are meant to check each other's count, we had better keep the old
reports and the extra receipt.

## Does keeping turnover help?

It can help with a particular set of figures. If every debit and credit
on a report is zero, there were no postings of positive amounts anywhere
in the book. A net zero gives no such assurance.

But suppose we want a **guarantee for all books**. Which individual
accounts can we always recover if we retain both gross columns of both
reports and of any pinned accounts? Exactly the ones we could already
recover net. There are two directions to prove.

### A net ambiguity can survive identical gross reports

Take two detailed books that the reports cannot distinguish net. At
each original account let the two T-accounts be `a // b` and `c // d`.
Add the other book's credits to **both** columns of each:

```text
    first book    a // b    becomes    (a + d) // (b + d)
    second book   c // d    becomes    (c + b) // (d + b)
```

Neither detailed net balance changes. Adding up a report line commutes
with this operation. On that line the new credits are plainly equal.
The new debits are equal because **that is the definition of Pacioli
equality** on the old line: $a+d=c+b$, now with the letters standing
for the sums on that line. The same argument works on any saved account
whose net agreed.

We have manufactured two balanced books that agree down to the last
report column, while keeping the original disagreement in the detail.
This is a proof about possible records. We would never add fictitious
turnover to the actual journal.

### A net guarantee recovers both columns

Conversely, take two books that agree gross on the reports and the
saved accounts. Make a third book with **the debits of the first and
the credits of the second**. It balances: even one equal gross report
guarantees the same trial totals. It gives the same reports and the
same saved columns as both originals.

Suppose the net on a particular account is determined. The third book
must have that net too. Compare it to the first book. The debits there
are literally the same, so the credits must agree. Compare it to the
second. This time the credits agree, so the debits must agree.

[`Turnover.Pair.padding` and `columns`](src/Pacioli/Turnover.agda)
prove these claims. They carry the cycle test and the minimum receipt
count over to gross recovery, with gross amounts on the receipt. They
do **not** carry over the freedom to choose arbitrary figures. Even on
a tree the [two gross reports can be impossible](STATEMENTS.md#gross-columns-give-uniqueness-without-that-freedom).
Unsigned columns cannot borrow a negative posting from a neighbour.

## The next call is where the missing number matters

Return to the allocator, just before Ada calls `return(A)`. It has one
live page against Ada and one live borrower against A. The two checks
would pass on either day. The one figure on the receipt lets it ask
the question the protocol actually needs answered.

```agda
minimumOpening wrong "Ada:A" "page"
balances wrong "page"
```

The first answer is 1. Tuesday's history would have needed an existing
loan of A to Ada to justify that return. The second prints the four
corners of the discrepancy and a perfectly clear pool.

The graph cannot tell us who may return a page. We had to say that at
the beginning. Nor can a closing balance certify that a rule held at
every earlier instant. What the graph can do is take a proposed set of
accounts, name a question those accounts leave open, and **write the
entries that make the omission matter**.

There is a price for turning two reports into independent coordinates.
Send December's balance sheet with November's income statement. The
figures alone can never betray the mix-up. [Which statement is wrong?](REDUNDANCY.md)
asks how much to record twice if we want to catch a mistake, and how
much more if we want to put it right.
