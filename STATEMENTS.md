# Between two balance sheets

The company's bank balance rose by €33 in January. Its equity fell by
€17. The income statement shows a loss of €5.

**Where did the other €12 go?**

Give us the two balance sheets and the income statement for the month.
We can tell you which part of the ledger to look in. To find out what
the company actually did, we'll have to open the books.

## The €12 bypassed the income statement

Here is the company from [the year-end close](REPORTS.md), one month
later. The bank is its only asset and the loan its only liability.

| Balance sheet, EUR | 31 December | 31 January | Change |
| --- | ---: | ---: | ---: |
| Bank | 207 | 240 | +33 |
| Loan | 40 | 90 | +50 |
| **Equity** | **167** | **150** | **−17** |

The company owes €50 more than it did in December. That more than
accounts for the extra cash. But did the company lose €17 running the
business? Here is the income statement for the interval between the two
dates.

| Income statement, EUR | January |
| --- | ---: |
| Net revenue | 0 |
| Shipping | 5 |
| **Profit (loss)** | **−5** |

Of the €17 fall in equity, €5 went through the income statement. That
leaves **a net debit of €12 directly to equity**. The company has only
one account for such entries, retained earnings. Now we know where to
look.

Run `agda -I src/Books/Statements.agda` and ask for the register on
that line, restricted to January's entries:

```agda
January.Lines.register January.movements "Retained earnings" "EUR"
```

```text
2027-01-08  Dividend                               -12       -12 EUR
```

Try `January.Lines.daybook January.movements` for the rest of the story.
The company borrowed €50, paid a dividend of €12 and paid the courier
€5. Cash rose by €33. We can now read the change in equity in the other
direction:

```text
   Opening equity       Direct equity changes      Profit       Closing equity
        167          +           (−12)          +   (−5)     =       150
```

In [the sample books](src/Books/Statements.agda) `January.changesInEquity "EUR"`
gets the −12 by reading the postings to retained earnings. We got it by
hiding those postings and working backwards. Why must the two answers
agree?

## We can read profit with the income accounts covered up

Here are the postings for **January alone**, grouped by the job each
account does in the statements. A debit reading takes debits less credits.
A credit reading reverses the subtraction.

| Role | January debits | January credits | Reading | Movement |
| --- | ---: | ---: | --- | ---: |
| A · Assets | 50 | 17 | Debit | +33 |
| L · Liabilities | 0 | 50 | Credit | +50 |
| K · Permanent equity | 12 | 0 | Credit | −12 |
| R · Revenue | 0 | 0 | Credit | 0 |
| X · Expenses | 5 | 0 | Debit | +5 |

K is the part of equity we keep apart from revenue and expenses. It can
include paid-in capital, drawings and retained earnings. The letter E is
reserved for **total** equity, including earnings still sitting in the
revenue and expense accounts.

Cover the last two rows. Group the first three into a single T-account:

```text
    assets        liabilities       permanent equity         profit
  [50 // 17]   +   [0 // 50]    +     [12 // 0]        =   [62 // 67]
```

Read it on the debit side: 62 − 67 = −5. The loan cancels inside this
account. So does the dividend. The courier payment has only one end
inside it. Its other end is a debit to expenses.

Now uncover the last two rows. We have an ordinary three-account ledger:
profit, revenue and expenses. Its trial balance says the debit balance
of the first account must equal the credit balance of the other two
together. That's **profit = revenue − expenses**.

This is how [Financial](src/Pacioli/Financial.agda) computes profit.
`performance` reads the first account. `earned` proves that we get the
same number by subtracting expenses from revenue. The calculation uses
two disjoint sets of postings. They still come from the same journal.
If we charge the dividend to shipping, both calculations will agree on
the wrong loss of €17.

## Each statement groups what the other one separates

Start with the five roles. Draw one line around K, R and X to get the
equity account E. Start again and draw a line around A, L and K to get
the profit account P. These are two [quotient reports](REPORTS.md).
Here is the whole classification, one column per source account:

| Send this role … | A | L | K | R | X |
| --- | :---: | :---: | :---: | :---: | :---: |
| … to the balance sheet | A | L | **E** | **E** | **E** |
| … to the income statement | **P** | **P** | **P** | R | X |

For a moment, apply both reports to **exactly the same entries**. The
letters below mean net amounts in their usual readings. If the entries
are January's, the balance sheet row gives *changes* in position.

| Report | Read the grouped account | Its trial balance says |
| --- | --- | --- |
| Balance sheet | E = K + R − X | A = L + E |
| Income statement | P = A − L − K | P = R − X |

The two large groups meet at K. We can read A and L straight off the
first report and R and X straight off the second. Neither shows K on
its own. But E = K + P, so **K = E − P**. That's how we found the €12.

What net change could escape both reports? If the balance sheet stays
the same, only K, R and X can change. If the income statement stays the
same, only A, L and K can change. That leaves K alone. A change to just
one balance would break the trial balance.

Inside a role there's still plenty of room to move. We can transfer cash
from one bank to another without changing either statement's totals.

### Any two balanced net reports fit together

Suppose we make up a balance sheet satisfying A = L + E and, quite
independently, an income statement satisfying P = R − X. Can they be
reports on the same five accounts? Yes. Put these amounts on the books:

```text
    A       L       K       R       X
    A       L     E − P     R       X
```

The five accounts balance because L + (E − P) + R − X = L + E = A.
Both reports give back just what we supplied. And we had no choice about
any of the five balances. A pair of balanced three-account ledgers is
another way to keep one balanced five-account ledger, at net amounts.

`Financial.Totals.join` does this without introducing signed postings.
It adds the **T-accounts** E and P to form K. Why add when we just
subtracted? We read E and K on the credit side and P on the debit side.
The credit reading of P is the negative of the profit figure.
`sheet-join` and `income-join` give back the two reports. `join-reports`
gives back the original five balances in the other direction.

This freedom concerns the five roles, with arbitrary balanced postings.
A particular chart can impose further restrictions. A firm with no
liability account can only report zero liabilities.

### Gross columns give uniqueness without that freedom

Keep the debit and credit columns of both reports. We can still identify
all five original T-accounts if the reports came from the same books.
Four appear intact. To find K, remove the debits of R and X from the
debits of E, and likewise for credits. `jointly-gross` proves uniqueness
even for rows that fail the trial balance.

But try putting these two reports together:

| Balance sheet | Debits // credits | Income statement | Debits // credits |
| --- | ---: | --- | ---: |
| A | `1 // 0` | P | `0 // 0` |
| L | `0 // 1` | R | `0 // 1` |
| E | `0 // 0` | X | `1 // 0` |

Each has total debits of 1 and total credits of 1. Yet E has no debits
at all. How could it contain the debit of 1 to X? At net amounts the
problem disappears. Debit A and credit L by 1, then debit X and credit R
by 1. Now E and P each come to `1 // 1`. All six net figures are right.

## Position needs a date. Income needs an interval.

We don't usually hand someone two reports on the same entries. The bank
balance should include the €100 the company started with. This year's
revenue shouldn't include anything earned last year.

[Pacioli.Statements](src/Pacioli/Statements.agda) takes a single layout
and two pieces of journal. Here is the annual report:

```agda
open import Pacioli.Statements
open import Books.YearEnd using (company; opening; operations)

layout : Layout company
layout = classify do
  item asset     "Bank"              [ "bank" ]
  item liability "Loan"              [ "loan" ]
  item capital   "Retained earnings" [ "retained" ]
  item revenue   "Consulting"        [ "consulting" ]
  item revenue   "Sales"             [ "sales" ]
  item revenue   "Sales returns"     [ "returns" ]
  item expense   "Fees"              [ "fees" ]
  item expense   "Shipping"          [ "shipping" ]
  end

module Annual = ForPeriod layout "2026" opening operations
```

`classify` checks that every account occurs once and that the headings
are distinct. A line can take several accounts. Several lines can have
the same role. Sales returns normally have a debit balance. Assigning
them to revenue presents the €5 refund as −5 on the income statement.

In `ForPeriod layout label before during`, the **journal boundary**
selects the period. `label` is for printing. Dates and descriptions stay
on the entries; we don't parse them or sort by them.

| Post this journal | Read this figure |
| --- | --- |
| `before` | Opening balance sheet |
| `during` | Income statement and direct movement in permanent equity |
| `before ++ during` | Closing balance sheet |

[Journal](src/Pacioli/Journal.agda) proves that adding the first two
ledgers gives the third, down to both columns of each account
(`close-sum`). Grouping preserves addition. So we can apply E = K + P
to the middle row and add the change in E to the opening equity.

`ForPeriod.linked` proves four things about the resulting figures, for
each commodity separately:

1. The opening balance sheet balances.
2. Profit equals revenue less expenses for the period.
3. Closing equity equals opening equity plus direct equity changes plus profit.
4. The closing balance sheet balances.

There is no need to assume that last year's revenue and expenses started
this period at zero. Try the following in `agda -I src/Books/Statements.agda`:

```agda
Annual.report "EUR"
Close.report "EUR"
January.report "EUR"
```

## A close takes the other side of the income statement

The middle query treats the [five closing entries](REPORTS.md#closing-writes-something-back-into-the-books)
as a little period of their own. Look what happens between the year's
business and January's:

| EUR | Revenue | Expenses | Profit | Direct equity | Opening equity | Closing equity |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2026 operations | 120 | 13 | 107 | 0 | 60 | 167 |
| Closing entries only | −120 | −13 | −107 | +107 | 167 | 167 |
| January 2027 | 0 | 5 | −5 | −12 | 167 | 150 |

There was no second event in which the business lost €107. The close
put a net debit of €120 on revenue and a credit of €13 on expenses. It
put the difference into retained earnings. Every transfer stayed inside
E, so the balance sheet sees zero net movement. The income statement
sees **the exact reverse of the year's income statement**.

That is why we put the close *after* the operations we want to report.
Include both in `during` and the income statement will say zero. It's
also why we say *direct equity changes* rather than *owner transactions*.
In January the line records a dividend. In the close it records the other
side of the sweep into retained earnings.

Can we turn this observation into a test for a bookkeeper's proposed
entries? [What the closing entries remember](CLOSING.md) proves that
we can check a close from the income lines alone. It also shows why
checking just the €107 would let a mistake through to January.

## How much of December does January need?

In one set of books we post the five closing entries. In another we go
straight on to the January journal. Compare:

```agda
January.balanceSheet "EUR"
WithoutClose.balanceSheet "EUR"
```

| EUR | Retained, 31 Jan | Unclosed earnings, 31 Jan | Total equity, 31 Jan | January profit |
| --- | ---: | ---: | ---: | ---: |
| After the close | 155 | −5 | 150 | −5 |
| Without the close | 48 | 102 | 150 | −5 |

The €102 on the second line is last year's €107 less this month's loss
of €5. Calling it January's income would be off by the whole of last
year. The income statement gets January right in both cases.

Here's a tempting misuse of K = E − P. Take closing equity and subtract
January's profit: 150 − (−5) = 155. We've apparently found retained
earnings. It even checks out in the first set of books! In the second,
we're €107 off. We've used the equity of the whole history with the
profit of just one month.

Now put away **both** sets of December books. Keep just the December
balance sheet and the new journal:

```agda
carry Annual.closingSheet january "EUR"
January.figures "EUR"
```

The answers agree. A `Snapshot` records assets, liabilities and equity
with a proof that they balance in each unit. `carry` starts from that
position. `ForPeriod.carried` proves we get the same summary as if we
had posted the whole history. `same-month` uses it to compare the two
ways of starting January. The balance sheet is [enough to restart](ACCOUNTS.md#a-report-can-be-exact-and-still-be-a-bad-place-to-restart)
for the summary. The detailed lines still need the books.

### Now put away January's journal instead

Keep the two positions and the intervening income statement. Leave out
even the direct equity line. Subtract the opening balance sheet from the
closing one. We now have two reports on exactly the same interval, so
we can put the five accounts back together:

| Net movement | From the statements | EUR |
| --- | --- | ---: |
| Assets | 240 − 207 | +33 |
| Liabilities | 90 − 40 | +50 |
| Permanent equity | (150 − 167) − (−5) | −12 |
| Revenue | From income | 0 |
| Expenses | From income | +5 |

```agda
january-movements capital
January.net "EUR" capital
```

The first query uses `reconstruct` on the statements. The second reads
the journal. Both return `ℤ.negsuc 11`, Agda's way of writing −12.
`ForPeriod.recovered` proves the agreement for every role in every
period. `all-five` applies it to January.

We could have paid two dividends of €6. We could have received €8 from
an owner and paid out €20. The same five net movements would survive.
The statements together tell us **the net amount that bypassed income**. The
word *dividend*, the 8th of January and the single payment of €12 belong
to the history that produced them.
