# What the closing entries remember

We made no sales in January. Why does the bookkeeper want to close €13
of revenue?

Check the bank. It's right. So are the loan, retained earnings and total
equity. Last year's profit was €107 and January's loss was €5. **Both
profit figures are right too.**

The mistake is in a perfectly balanced entry on 31 December.

## Transferring the profit left the books open

Here is the entry, on the five accounts of [our company](REPORTS.md):

```text
2026-12-31  Transfer profit
  dr  revenue     107 EUR
  cr  retained    107 EUR
```

The company earned €120 of revenue and incurred €13 of expenses. We
transferred the difference to retained earnings. Look at the balances
on either side of the entry, in each account's usual reading:

| EUR | Bank | Loan | Retained | Revenue | Expenses | Total equity |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Before the entry | 207 | 40 | 60 | 120 | 13 | 167 |
| After the entry | 207 | 40 | 167 | **13** | **13** | 167 |
| What we wanted | 207 | 40 | 167 | **0** | **0** | 167 |

We left a credit of €13 on revenue and a debit of €13 on expenses.
They cancel when we ask how much profit remains to be transferred.
They don't cancel when we ask how much revenue remains to be closed.

In [January](STATEMENTS.md) the company borrows €50, pays a €12 dividend
and spends €5 on shipping. Ask for the next closing entries:

```text
2027-01-31  January
  dr  revenue      13 EUR
  cr  retained     13 EUR
2027-01-31  January
  dr  retained     18 EUR
  cr  expenses     18 EUR
```

There's our €13. We've also managed to turn a €5 courier bill into
€18 of expenses. The loss still comes to €5. An income statement taken
from January's entries alone gets every line right. The mistake was to
read the **standing balances** as January's movements.

Open [Books.Closing](src/Books/Closing.agda) with
`agda -I src/Books/Closing.agda`. All the queries below use that prompt.

```agda
balances (trial ++ profit-only) "EUR"
does (Sheet.isClose? trial profit-only)
daybook after-error
daybook (january-close month)
```

The test returns `false`. The last query starts from January alone.
It produces a single transfer: debit retained earnings €5, credit
expenses €5.

## Two requirements fix the net movement on every account

David Ellerman gives the instructions in a footnote. Start revenue and
expenses at zero, accumulate changes there, then make the changes to
equity and reset those accounts to zero. He allows “another transaction
or two” to do the job ([2014, note 11, pp. 499–500](https://ellerman.org/wp-content/uploads/2014/11/DEB-MathTreatment-reprint.pdf)).
How much freedom does the bookkeeper have?

Take the balance sheet as a rule for grouping accounts. Choose one
member of each group to **carry** its balance forward. In our journal
language the first member carries it:

| Balance sheet line | Carrier | Accounts to clear |
| --- | --- | --- |
| Bank | Bank | |
| Loan | Loan | |
| Equity | Retained earnings | Revenue, expenses |

Call the accounts in the last column **temporary**. A proposed journal
closes these books exactly when posting it does two things:

1. It leaves every net balance on the balance sheet unchanged.
2. It leaves every temporary account at zero, individually.

These are the two parts of `View.IsClose` in
[Reports](src/Pacioli/Reports.agda). They apply to the journal as a
whole, in every commodity. The first test alone accepts the €107 entry.
The second alone would let us reverse the entire year, opening balances
and all.

Now cover the original five accounts. Can we fill in the balances
**after** a valid close from the balance sheet alone? Yes. Write zero on
every temporary. There's only one place left in each group for the
balance to go. In particular, retained earnings must be €167.

Uncover the original balances and subtract. We've just found the net
movement required on **every account**. Here are two ways of writing it:

| | Debit | Credit |
| --- | --- | --- |
| One compound entry | Revenue 120 | Expenses 13, retained 107 |
| First transfer | Revenue 120 | Retained 120 |
| Second transfer | Retained 13 | Expenses 13 |

```agda
does (Sheet.isClose? trial compound)
turnover compound "retained" "EUR"
turnover grouped "retained" "EUR"
```

The compound entry passes. Its postings to retained earnings show
`0 // 107`. The two transfers show `13 // 120`. Both give a credit
balance of €107. `View.unique-close` proves this agreement on all the
accounts for **any** two valid closes of the same books. It doesn't
require either bookkeeper to use our algorithm.

### The state and the entry have different laws

Write $b$ for the net ledger, $Q$ for grouping by balance sheet line and
$S$ for putting each line on its carrier. Read debits less credits
throughout the algebra so all the additions use the same signs. Write
$P=SQ$ for the operation on the original chart. `View.normal-form` says

$$
  \underbrace{b+C(b)}_{\text{after posting}} = P b,
  \qquad C(b)=P b-b.
$$

Here $C(b)$ is the net effect of the extra entries. Reporting what we
put on the carriers gives exactly what we put there, so $QS=1$ and
$P^2=P$. **Closing the closed books does nothing:** $C(Pb)=0$.
`View.reclose` goes further. The generator returns the empty list.

What if we feed it the *closing entries alone*? They report zero on
the balance sheet, so $P C(b)=0$. Now the answer is $C(C(b))=-C(b)$.
`View.isolated` proves that this second close undoes the first at net
amounts. Try three things that might all be called “closing twice”:

```agda
daybook (Sheet.closing "2027-01-01" "Reverse the close" (trial ++ compound))
daybook opposite
balances ((trial ++ compound) ++ compound) "EUR"
```

| What we do | What we get |
| --- | --- |
| Ask for a close of the already closed books | No entries |
| Ask for a close of `compound` alone | Two transfers reversing the compound entry |
| Post the same compound entry twice | Retained earnings of **€274**, revenue −€120, expenses −€13 |

Keep feeding just the output of the generator back in. After the first
call the lists alternate. The reason is that both the original books and
the second list cancel the first list on every temporary account. So
they agree there. At fixed date and memo, `View.alternates` gives back
the **exact first list** on the third call. In the example `again`, even
starting with the hand-written compound entry leads back to the usual
two transfers.

## Can we derive the income statement?

Put away the income statement. Keep the balance sheet grouping and the
three choices of carrier. Ask for a second report on the five accounts,
also made by grouping names and adding the postings on each line.
We'll call it a **companion** of this close if it can do two jobs:

1. Go blank at the close. On any books already cleared, every line of
   the second report must have zero net balance.
2. Make the pair complete. On the books before closing, the two
   reports together must determine all five net balances.

We haven't asked for a profit figure. We haven't even told the second
report which side of an account means an increase. Which names can it
put together?

### It has to pool the carriers

Borrow €1. Debit the bank and credit the loan. The resulting books have
no revenue or expenses. They're already cleared. If the second report
put the bank and the loan on different lines it would show two nonzero
balances. That breaks the first rule.

The same argument works between **any two carriers**. So the bank, loan
and retained earnings have to go together. Conversely, once they do,
every cleared ledger reads zero: all its nonzero balances land on one
line and the trial balance takes care of that line.

### It has to separate every temporary

What if the second report combined revenue and expenses? Post a debit
of €1 to expenses and a credit of €1 to revenue. The balance sheet sees
zero movement inside equity. Our proposed report also sees zero. Both
reports look just like empty books, but two accounts have moved.

What if a temporary shares a line of the second report with an account
in a *different* balance sheet group? The balance sheet can see a €1
transfer between them. How can we still lose it?

Compare the transfer with **its own closed books**, rather than with the
empty books. Their balance sheets agree by the definition of a close.
The second report reads zero on the transfer because both ends are on
one line. It reads zero on the closed version by our first rule. Yet the
temporary went from €1 to zero. That breaks the second rule.

This leaves exactly one partition:

| Second report | Members | Reading in our example |
| --- | --- | ---: |
| Profit | Bank, loan, retained earnings | 207 − 40 − 60 = 107 |
| Revenue | Revenue | 120 |
| Expenses | Expenses | 13 |

The name *profit* is our choice. Give that first line a debit reading.
Its balance must be the credit balance of everything outside it, by the
trial balance. That's revenue less expenses. **The income statement is
the most detailed grouping that goes blank at this close.**

The two reports really do suffice. Copy the individual temporary balances
from the second report. Within each balance sheet group subtract those
balances, in a common sign convention, from the group total. What's
left belongs to its carrier.

[Companion](src/Pacioli/Companion.agda) proves both directions for
arbitrary finite charts (`Balances.Probe.characterisation`). `finest`
shows that every other grouping erased by the close can be obtained by
grouping these lines further. On the five roles there are 52 partitions.
Five pool the carriers. Only one of those keeps the pair complete.
`Closing.Candidate.unique` in [Financial](src/Pacioli/Financial.agda)
identifies it with the income partition from [the statements](STATEMENTS.md),
up to the names and order of its lines.

The argument needs one nonzero amount to try the transfers, and the
freedom to post them. It concerns reports made by partitioning the
accounts. The theorem doesn't choose our accounting policy. If we group
two banks and sweep one into the other, it puts the swept bank on a line
of its own in the second report. We haven't discovered a new source of
revenue. **We decide which balances belong to the period.**

## The closing journal is a receipt for those balances

Call the second report $F$, for flow. Read the same entries first on the
position report and then on the flow report. Here's the whole test for a
proposed closing journal $c$:

$$
  c\text{ closes }b \quad\Longleftrightarrow\quad
  Qc=0 \quad\text{and}\quad Fc=-Fb.
$$

The first equation says the proposed entries leave position alone.
The second says they reverse **every** income line, since $F(b+c)=0$
exactly when the temporary balances are zero. Both checks use the
proposed entries in isolation. To run them we need the old income
figures. We never need to know what was in the bank.

Here is the pairing in the journal language. `balanceSheet` comes from
[Books.YearEnd](src/Books/YearEnd.agda). Agda checks the grouping when
we form `Pair`.

```agda
income : Report Operating.target
income = by do
  group "profit"   DB ("retained" ∷ "bank" ∷ "loan" ∷ [])
  group "revenue"  CB [ "revenue" ]
  group "expenses" DB [ "expenses" ]
  end

module Pair = Paired balanceSheet income {{tt}}
```

Take just the compound entry. We can read the year backwards out of it:

```agda
Pair.fromClose compound "revenue" "EUR"
Pair.fromClose compound "expenses" "EUR"
Pair.fromClose compound "profit" "EUR"
```

The answers are 120, 13 and 107. Now suppose someone hands us those
three figures on a piece of paper. We can write them as one balanced
entry **on the income chart**: debit profit 107, debit expenses 13,
credit revenue 120. That's `summary`. Try these four audits:

```agda
does (Pair.audit? summary compound)
does (Pair.audit? summary grouped)
does (Pair.audit? summary profit-only)
does (Pair.audit? summary (compound ++ project opening))
```

| Proposed entries | Position unchanged? | Reverse all income lines? | Pass? |
| --- | :---: | :---: | :---: |
| Compound entry | Yes | Yes | Yes |
| Two transfers | Yes | Yes | Yes |
| Transfer of €107 alone | Yes | No | No |
| Compound entry plus another copy of opening balances | No | Yes | No |

The last proposal would add another €100 to the bank. Every income line
still checks out. This is why we need both tests. `Paired.audit` in
[ClosingEntries](src/Pacioli/ClosingEntries.agda) proves that they are
equivalent to checking the close against the books **provided the supplied
figures are genuine**. Agreement between two pieces of paper can't
establish that the sales took place.

### The receipt also works in the other direction

```agda
daybook (Pair.fromIncome "2026-12-31" "Close to retained earnings" summary)
```

This prints the two transfers, down to their order, sides and amounts.
The generator puts the summary on the income report's representatives
and closes those books. They have the right temporary balances. That's
all the generator needs. It skips zero balances and never transfers an
account to itself.

`Paired.receipt` gives the exact statement. Fix the charts, date and memo.
Two journals have the same net income lines **if and only if** the
generator produces literally the same list of closing entries. One way
follows from the algorithm. For the other, read the income lines back
out of the common list. `from-income` proves that the three figures
regenerate the very journal we got from the whole year.

We can read the figures out of any valid close. We can predict the exact
entries only for a specified procedure. A human bookkeeper might split
the €120 into several amounts or put invoice numbers in the descriptions.

### With the balance sheet we can reopen the books

Keep a second piece of paper: debit bank 207, credit loan 40, credit
equity 167. That's `december`. Give us this and either valid close.
We can put every balance back where it stood **before** closing:

| EUR, normal readings | Bank | Loan | Retained | Revenue | Expenses |
| --- | ---: | ---: | ---: | ---: | ---: |
| Put the sheet on the carriers | 207 | 40 | 167 | 0 | 0 |
| Movement in the compound entry | 0 | 0 | +107 | −120 | −13 |
| Subtract the movement | **207** | **40** | **60** | **120** | **13** |

```agda
Sheet.reopen december compound "retained" "EUR"
Sheet.reopen december compound "revenue" "EUR"
Sheet.reopen december grouped "expenses" "EUR"
```

`View.reopened` proves the calculation $b=S(Qb)-c$ for any report,
accurate snapshot and valid close. `reopen` reads a balance. It doesn't
post a reversal. We recover the five net balances. We can't recover the
eight accounts that were [grouped to get them](REPORTS.md), the €5 refund
or its date.

There is a condition about time here. The close reverses whatever has
accumulated on the temporary accounts. We can call that *this year's*
income because those accounts started the year at zero. Otherwise we
need to take the difference between two dates or use the year's own
journal, as [the period statements](STATEMENTS.md) do.

## One later period can test the whole boundary

Suppose it's already January and we've been posting new business. Compare
three runs of the books:

| Run | What to post |
| --- | --- |
| Actual | The year, the proposed close, January |
| Uninterrupted | The year, January |
| Fresh | January alone |

The **balance sheet** of the actual run should agree with the uninterrupted
one. The **next closing entries** of the actual run should agree with the
fresh one. A close lets these two readers of one journal start at
different dates.

`Paired.boundary` proves the converse too. Pick **any one** later journal,
even an empty one. If both comparisons pass for that journal, the old
close was valid. There's no need to run every possible January.

Why can't a lucky month hide the error? Write $h$ for the new business.
The position comparison says $Q(b+c)+Qh=Qb+Qh$. Cancel $Qh$. The
receipt theorem turns the comparison of generated entries into
$F(b+c)+Fh=Fh$. Cancel $Fh$. What's left is exactly the pair of closing
tests. Use the same labels for both calls to the generator.

Our €107 entry passes the first comparison for every January. It fails
the second for every January. Comparing just the next **profit** would
miss the error for every January too: the extra revenue and the extra
expense are equal.

## The two reports give coordinates for the books

There's an algebraic way to say what the two pieces of paper are doing.
Work at net balances on the same span of entries. Split the ledger as

$$
   b = \underbrace{P b}_{\text{carried forward}}
       + \underbrace{(b-P b)}_{\text{opposite of the close}}.
$$

The first part lives entirely on the carriers. The second reports zero
on the balance sheet. Their only possible overlap is zero: a balance on
a carrier with no neighbours left to offset it shows up in full on its
line. This is a **direct sum**. The second part lies in the kernel of
$Q$, the changes we can make with [internal transfers](REPORTS.md#a-witness-to-equality-can-go-in-the-daybook).
The income statement gives us coordinates for that kernel. To see why,
give us any such change. Its position is zero, so its income lines alone
determine it.

In particular, *any* two balanced net reports on these charts fit
together. Given position $x$ and income $y$, put the income lines on
chosen representatives. Call that operation $T$. Read the resulting
position and correct it on the carriers:

$$
   b = T y + S(x-Q T y).
$$

Reporting on the balance sheet gives $QTy+x-QTy=x$. Reporting on the
income statement gives $y$: the correction is balanced and lies entirely
on the carriers, so it's invisible there. Completeness makes this the
unique net solution. `Companion.Balances.Split` constructs it and proves
both round trips. For our company it says retained earnings must be
equity less profit, 167 − 107 = 60.

[The geometry of missing information](GEOMETRY.md#why-the-financial-statements-work)
derives the same €60 without choosing any carriers. It also asks what
happens if we want the eight balances behind these five. Which three
extra figures should we have kept?

When does $QTy$ vanish, so that we can simply **add** the lifted
reports $Sx+Ty$? That depends on which account carries profit.

## On a copy of the books, close backwards

Keep the income statement unchanged. Treat the bank and the loan as the
temporary accounts. Carry their balances to retained earnings. This is
a mathematical experiment on a copy of the original five accounts.

```agda
daybook mirror
balances (trial ++ mirror) "EUR"
balances ((trial ++ compound) ++ mirror) "EUR"
```

The mirror close debits retained earnings 207 and credits the bank 207,
then debits the loan 40 and credits retained earnings 40. Read across
the second row below. A **debit** of €107 sits in retained earnings.

| What remains, EUR | Bank | Loan | Retained | Revenue | Expenses |
| --- | ---: | ---: | ---: | ---: | ---: |
| After the ordinary close | 207 | 40 | 167 | 0 | 0 |
| After the mirror close | 0 | 0 | −107 | 120 | 13 |
| Add the two rows | **207** | **40** | **60** | **120** | **13** |

The first row gives the year's position with zero income. The second
gives the year's income with zero position. Their sum is the original
ledger. Each row contains one copy of the year plus an adjustment.
So the **two adjustments together reverse the year**, opening balances
included. The last query returns five zeros. `Paired.reversal` proves
this even for hand-written closes. Compute both adjustments from the
**same original books**.

### Moving one name breaks the symmetry

Change the order of the profit group from `retained, bank, loan` to
`bank, retained, loan`. We haven't changed a single figure on either
report. We can still read, generate and audit the ordinary close. But
the mirror operation now carries the €107 debit to the bank.

```agda
balances remainder "EUR"
```

After both adjustments there's €107 in the bank and a credit of €107
in retained earnings. This time the two reports still determine the
books, but we need the correction in the formula above.

Here's the general test. On account **names**, let $p$ send each name
to its position carrier and $u$ to its income carrier. Follow a credit
to revenue along both routes:

| Route | Profit carried by retained | Profit carried by bank |
| --- | --- | --- |
| Position, then income | Revenue → retained → retained | Revenue → retained → bank |
| Income, then position | Revenue → revenue → retained | Revenue → revenue → retained |

The routes must agree on every account. This is what it means for the
maps to **commute**. The first route always ends at the carrier of
profit because the income report pools all position carriers. On a
temporary, the second route goes straight to its ordinary carrier.
So every temporary must close to the very account that carries profit.

`Reciprocity.symmetry` proves that commutation is equivalent to the two
reports being companions in both directions. With a nonzero amount to
test, `Balances.reciprocal` shows that this is also exactly when adding
the two lifted reports works on **all** balanced net books.

### At gross amounts we can locate the extra copy

Go back to the choice of retained earnings in both directions. This
time lift the two **projected journals**, without posting any closing
entries. Every original posting appears twice. One copy stays where it
was. The other lands on retained earnings. Check the arithmetic:

| What lands on retained | Debits | Credits |
| --- | ---: | ---: |
| Equity from the balance sheet | 18 | 185 |
| Profit from the income statement | 222 | 115 |
| Together | **240** | **300** |
| Original retained earnings | 0 | 60 |
| Extra copy | **240** | **240** |

```agda
turnover lifted "retained" "EUR"
```

Those last two numbers are the year's **entire trial totals**. They
vanish at net balances for the precise reason that the books balance.

Write $U=TF$ for lifting the income report, just as $P=SQ$ lifts the
position report. Even with the wrong carrier, and even on an unbalanced
row $f$, `Reciprocity.Balances.gross` gives an identity of both columns:

$$
  P f + U f = f + P U f.
$$

Follow one posting. If $u$ leaves it alone, the income copy stays put
and the position copy goes to $p(u(i))$. If $u$ moves it, both ends of
that move are position carriers. This time the position copy stays put
and the income copy goes to $p(u(i))$. That accounts for every posting.
When the maps commute, the destination of the extra copy is the same
for every name. `trial` proves the formula with the trial totals there.

Go back to January's €13. A debit of €13 to expenses and a credit of
€13 to revenue are invisible on the balance sheet. They're invisible in
profit too. But the next close has to clear both accounts.
**What December must remember in its closing entries is exactly what
January needs to forget in its opening balances.**
