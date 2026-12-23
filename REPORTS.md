# The balance sheet comes before the close

Two bookkeepers close the same year. One writes five entries, the other
writes two. Both arrive at €167 of equity. We can get **the very same
balance sheet without writing a single closing entry**. What did the
bookkeepers do?

Chapter V of [*Algebraic Models for Accounting Systems*](https://doi.org/10.1142/7445)
gives an answer to half the question. Group accounts together, treat each
group as one account, and we have another accounting system. This is the
**quotient**. It has its own transactions and balances. We can keep books
in it. We can even make a report on it.

For the other half, ask the bookkeepers to show us their journals. The
two closes disagree by €10 in **each** column of the equity account.
We can trace the whole discrepancy to one €5 refund.

## Five accounts give two readings of the same year

[Our company](src/Books/YearEnd.agda) opens with €100 in the bank, of
which €40 is borrowed. It earns €100 consulting, pays a €3 fee, sells
something for €25, refunds €5 and spends €10 on shipping. There are no
owner contributions or distributions during the year.

We keep eight accounts. For the first report we bring the three revenue
accounts together and the two expense accounts together. Here are the
resulting five accounts, in euros:

| | Account | Includes | Debits | Credits | Normal balance |
| ---: | --- | --- | ---: | ---: | ---: |
| 1 | Bank | Bank | 222 | 15 | 207 |
| 2 | Retained earnings | Retained earnings | 0 | 60 | 60 |
| 3 | Loan | Loan | 0 | 40 | 40 |
| 4 | Revenue | Consulting, sales, returns | 5 | 125 | 120 |
| 5 | Expenses | Fees, shipping | 13 | 0 | 13 |
| | Trial totals | | 240 | 240 | |

Now read across the books in two ways. We have €207 in the bank and owe
€40, leaving **€167**. We also have an account of how we came by it. We
brought €60 into the year and earned €107 (€120 less €13), giving **€167**
again.

That second calculation amounts to drawing a line around accounts 2, 4
and 5. Add their debits together and their credits together:

```text
   retained       revenue        expenses         equity
  [0 // 60]   +  [5 // 125]  +  [13 // 0]   =  [18 // 185]
```

Read equity on the credit side: 185 − 18 = 167. Adding the normal balances
of those three accounts would give 193. A positive expense is a debit;
positive revenue is a credit. **Group the postings first. Choose the
reading for the new account.**

This is the partition `{1}, {2,4,5}, {3}` in examples 5.2.1 and 5.2.2 of
Cruz Rambaud, García Pérez, Nehmer and Robinson (pp. 99–100). The book's
example is symbolic. The names and amounts here are ours. To see their
calculation, use debit less credit *everywhere*:

```text
    bank   retained   loan   revenue   expenses
    (207,    −60,     −40,    −120,      13)
                         ↓
    (207,    −167,    −40)
    bank    equity    loan
```

The middle coordinate must be the negative of the other two put
together. The five-account ledger explains that number. The three-account
balance sheet no longer says how much we earned this year.

## A report has a journal of its own

Here is the second report in [Books.YearEnd](src/Books/YearEnd.agda).
`Operating` is the first report's view of the books. Its five accounts
are the names available to the second report.

```agda
balanceSheet : Report Operating.target
balanceSheet = by do
  group "bank"   DB [ "bank" ]
  group "equity" CB ("retained" ∷ "revenue" ∷ "expenses" ∷ [])
  group "loan"   CB [ "loan" ]
  end

module Sheet = View balanceSheet

sheet : Sheet.Journal
sheet = Sheet.project trial
```

`by` checks a partition. Each source account must occur **exactly once**,
including accounts with a zero balance. A second mention on the same line
counts twice. Each group needs a member and a unique heading. The chart
keeps its commodities. We can't make a euro debit balance a dollar credit
by putting them under the same heading.

`project` goes through the journal and changes the account name on each
posting. It keeps the date, description, side, amount, unit and order.
The projected journal works with the ordinary `daybook`, `register`,
`turnover` and `balance` operations. Try `agda -I src/Books/YearEnd.agda`
and enter these one at a time:

```agda
Operating.balances trial "EUR"
Sheet.balances sheet "EUR"
Sheet.turnover sheet "equity" "EUR"
Sheet.register sheet "equity" "EUR"
```

The register can still tell us about the refund. The pair `18 // 185`
has lost its date. The balance 167 has lost even the size of the two
columns. We need to say which of these three records we mean by “the
report” before we can say what it forgets.

### We can post first or report first

Let $q$ send each detailed account to its reporting line. Write $Q$ for
what this does to a ledger: add all the T-accounts on each line,
commodity by commodity.

$$
  (Qb)_j = \sum_{i\,:\,q(i)=j} b_i.
$$

Suppose the bookkeeper has already posted a thousand entries. Must we
go back and reclassify each one to get the report's gross figures? No.
We can add up the posted accounts instead. For one transaction $x$ the
reason is $Q(b+x)=Qb+Qx$. It makes no difference whether we add down
the accounts first or across the group first. This works all the way
through the journal, starting at any opening ledger.

[Reporting](src/Pacioli/Reporting.agda) proves this for **both columns**
(`Along.post-journal`). `View.project-close` in
[Reports](src/Pacioli/Reports.agda) proves it for the actual dated journal.
Even on a raw row that fails to balance, `total-collect` says the debit
total and the credit total each survive intact. Grouping can't repair
a missing credit.

The book calls the report a *homomorphism* (pp. 97–98). The operation we
care about here is posting. We can give the smaller set of books today's
balance and tomorrow's projected transaction and let it carry on adding.
For net transactions `Along.hom` also proves that reversing a transaction
and reporting it commute.

### We can make a report on a report

There is no need to write a second list of all eight accounts to get the
balance sheet directly:

```agda
module Direct = View (operating then balanceSheet)
```

Follow a single posting. A debit to returns becomes a debit to revenue
and then a debit to equity. The composed report sends it straight to
equity. `InStages.postings` proves line-by-line agreement for every
journal. `InStages.totals` proves equality of the resulting gross accounts.
At the level of sums `collect-∘` says that grouping in stages agrees with
grouping once. `collect-id` says that leaving each name alone gives back
the original row.

The book's iterated quotient theorem (5.4.4, p. 117) gives an
**isomorphism**. A group of groups and a group of original names are
different descriptions of the same classification. Our `then` uses the
second report's names and order for both routes, so we can compare their
postings directly.

## Closing writes something back into the books

Look at retained earnings on the five-account report. It still says 60.
We want it to say 167 and we want revenue and expenses to start the next
year at zero. Reading the balance sheet did nothing to those accounts.

To make entries we need one more choice. **Which account in each group
will carry the balance forward?** In `by` the first member does. Moving
`retained` to the end of the equity group would leave every report figure
alone and change where the closing entries go. In a composed report we
follow these choices back through the charts in reverse order.

In the journal language, `close` posts the given journal to an empty
ledger. A report's `closing` returns **additional entries on its source
chart**. We supply the date and memo and decide whether to append them.
The operation takes the journal we give it; it doesn't filter by date.

```agda
detailed = Direct.closing date memo year
grouped  = Sheet.closing date memo trial
```

Try `daybook detailed` and `Operating.daybook grouped`. Here are the
actual postings, all dated 31 December:

| Close on eight accounts | Debit | Credit | EUR |
| ---: | --- | --- | ---: |
| 1 | Consulting | Retained | 100 |
| 2 | Sales | Retained | 25 |
| 3 | Retained | Returns | 5 |
| 4 | Retained | Fees | 3 |
| 5 | Retained | Shipping | 10 |

| Close on five accounts | Debit | Credit | EUR |
| ---: | --- | --- | ---: |
| 1 | Revenue | Retained | 120 |
| 2 | Retained | Expenses | 13 |

Compare the results **on the five accounts**, where we can still see
whether the temporary accounts cleared:

```agda
Operating.balances (Operating.project (year ++ detailed)) "EUR"
Operating.balances (trial ++ grouped) "EUR"
```

Both say bank 207, retained 167, loan 40, revenue 0, expenses 0.
`InStages.closing` proves this agreement on every intermediate account
and commodity for any two composable reports. Now look at equity:

```agda
Direct.turnover (Direct.project (year ++ detailed)) "equity" "EUR"
Sheet.turnover (Sheet.project (trial ++ grouped)) "equity" "EUR"
```

| Equity | Debits | Credits | Credit balance |
| --- | ---: | ---: | ---: |
| Before either close | 18 | 185 | 167 |
| Close in detail, then report | 161 | 328 | 167 |
| Group first, then close and report | 151 | 318 | 167 |

Each closing entry has **both ends inside equity**. Closing in detail
adds 100 + 25 + 5 + 3 + 10 = 143 to each column. Grouping first adds
120 + 13 = 133. Where did the ten go?

Pick out €5 of the sale that we later refunded. In detail we transfer
that €5 from sales to retained earnings and €5 back out of retained
earnings to clear returns. Both transfers contribute a debit and a credit
to equity. Grouping first lets the refund offset that part of the sale
*before* we compute the closing entries. Neither transfer is needed.
**The refund is in both journals. The difference is in the work we do
to close them.**

## A choice of representative is only a one-way inverse

Here is the algebra behind those entries. Pick a representative for each
reporting line. Given a report, put the entire line on that one detailed
account and put zero on its neighbours. Call this operation $S$.

Reporting that arrangement gives back exactly what we started with:
$QS=1$. This is a *section* of the report. It proves that every balanced
row on the smaller chart can occur as a report. The book's canonical map
sends a name to its class (5.3.2, p. 111). `Quotient.section` and
`Quotient.onto` give the calculation on our rows and transactions.

Going the other way needn't take us home. For example, we can put
`18 // 185` entirely on retained earnings and zero out the temporary
accounts. That would give us a ledger consistent with the balance sheet.
It would reproduce **neither** bookkeeper's gross columns.

Pass now to net balances, using [equality in the Pacioli group](FOUNDATIONS.md#reversal-gives-inverses-before-we-choose-signs).
On this reading we can say exactly what closing does. It takes the ledger
$b$ to $SQb$. The effect of the journal we must add is therefore

$$
  C(b) = SQb - b.
$$

Applying $Q$ gives zero. Applying the close a second time has no further
net effect, since $SQSQ=SQ$. In the example `cleared` checks the stronger
computational fact that asking for closing entries again returns an empty
list. There's nothing left to move.

This also explains the agreement on all five accounts. Let $P$ be the
first report, from eight accounts to five, with section $R$. Keep $Q$
and $S$ for the second report and its section. The direct close leaves
$RSQPb$ on the eight accounts. Read that on the five accounts and we get

$$
  P\,R\,S\,Q\,P b = S\,Q\,P b,
$$

precisely the result of closing the five-account ledger. The cancellation
$PR=1$ works even on gross figures. The step that needed net equality was
identifying the result of **posting a close** with the chosen arrangement
of the balances.

## A witness to equality can go in the daybook

Suppose two sets of detailed books give the same net report. How far
apart can they be? [Reconciliation](src/Pacioli/Reconciliation.agda)
proves an exact answer (`Using.exact`):

> Two ledgers agree on every reported net balance if and only if we can
> make all their detailed net balances agree by posting transfers
> **within reporting lines** to the first ledger.

One direction is easy. A debit and an equal credit within a line make
a zero-term there. For the converse, **close the difference**. If $Qb=Qc$,
the difference $b-c$ reports zero on every line. The closing formula gives

$$
  C(b-c) = SQ(b-c) - (b-c) = c-b.
$$

Add those entries to $b$ and we arrive at $c$. No single transfer crosses
a reporting line. For each account we clear its net difference against
its own representative. A debit balance needs a credit to clear it, and
conversely. The algorithm skips zero amounts and transfers to self. If
one non-representative account is long euros and short dollars, the two
transfers go in opposite directions.

In the language of groups, the **kernel** of the report consists of the
balanced changes it sends to zero. The calculation says exactly what
generates that kernel: ordinary internal transfers. This is where the
quotient of *account names* becomes a quotient of *balances*. It tells
us which detailed balances the report identifies and gives us a way to
move between them.

### The studio's missing €40

Open [Books.Reports](src/Books/Reports.agda) with
`agda -I src/Books/Reports.agda`. Our [studio](src/Books/Chart.agda)
has €597 in the bank at the end of January. In February it takes €40
out of an ATM. The report groups the bank and the cash drawer together.

| EUR | Bank | Cash | Assets, gross | Assets, net |
| --- | ---: | ---: | --- | ---: |
| January | 597 | 0 | `597 // 0` | 597 |
| After the withdrawal | 557 | 40 | `637 // 40` | 597 |

```agda
Activity.daybook (Activity.project february)
Activity.register period "assets" "EUR"
Activity.balances period "USD"
Maybe.map Detail.daybook adjustment
```

The daybook has a debit of 40 to assets and a credit of 40 to assets.
The register has a transaction with change zero. The twenty dollars in
the drawer stay in their own column. The last expression prints the
entries proposed by this call:

```agda
adjustment = Activity.reconcile "2026-02-28" "Reconcile cash" january books
```

```text
2026-02-28  Reconcile cash
  dr  assets:cash    40 EUR
  cr  assets:bank    40 EUR
```

The last two arguments are **both detailed journals**. The reported net
balances alone could never tell us that €40 had left the bank. `reconcile`
uses the grouping to decide which differences it can settle internally:

| Result | Meaning |
| --- | --- |
| `just additions` | Append these entries to the first journal to match the second's detailed balances. |
| `just []` | The detailed balances already match. There is nothing to append. |
| `nothing` | Some reported balance differs. No journal confined to these groups can do it. |

`View.reconciled` certifies the answer using the same named `balance`
calls we use to check a statement. [Adjustments](src/Pacioli/Adjustments.agda)
proves that issuing dated postings for the computed transfers implements
them down to the gross columns, including transfers with several units.

Here the generated postings happen to match those in the original
[February journal](src/Books.agda). The date doesn't. The withdrawal
took place on 3 February. We supplied the 28th. Two withdrawals of €20
would have given us exactly the same proposed adjustment. The calculation
shows how to reconcile the balances. It can't tell us what happened.

## Which questions can we take to the smaller books?

“Do we have at least €580 in liquid assets?” has the same answer in both
rows of the studio table. “Do we have at least €580 in the bank?” changes
from yes to no. The first question works for **every** ledger on this
report. A single withdrawal disproves the second.

There is a general test. Start with any question about net balances. The
answer can be a number, a yes or no, or something else entirely. **Can a
single transfer inside one reporting line ever change the answer?**

If so, we have two ledgers with identical net reports and different answers.
If not, every step of a close preserves the answer. To answer from the
report alone, put each line on its representative and ask the original
question of those books. We know this works because closing the actual
books would take them to just those balances. Any other correct way of
reading the report must agree: the books we just constructed really do
give that report.

`Using.Question.criterion` and `unique` prove this universal property.
It concerns questions about net balances. A question about turnover,
a transaction date or the cost of the [oldest unsold lot](FOUNDATIONS.md#a-sale-needs-two-readings)
needs a different starting record.

The book takes images of its transaction and balance sets under the
grouping (chapter V, pp. 98–100). Here we take all balanced rows over
integral quantities in each commodity. The two reports in `Books.YearEnd`
follow the book's two successive quotients for closing (pp. 101–102).
Keeping the unsigned columns, generating dated entries and comparing
their turnover are the extra work we do in Pacioli. They let us distinguish
two acts that give the same balance sheet: **reading the year that just
ended and preparing the accounts in which to write the next one.**

What would we see if we grouped the bank, the loan and retained earnings
together instead? The three lines left on the page would be **profit,
revenue and expenses**. [Between two balance sheets](STATEMENTS.md) puts
this second report alongside the first and uses the pair to recover all
five net movements in January. [What the closing entries remember](CLOSING.md)
asks why we chose that particular group. It's the only partition that
lets us recover all five balances with the balance sheet and goes to
zero on every line when we close to retained earnings.
