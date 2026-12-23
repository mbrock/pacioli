# Which statement is wrong?

Someone has put the wrong income statement in the envelope. Can we tell?

| Balance sheet | EUR | Income statement | EUR |
| --- | ---: | --- | ---: |
| Bank | 207 | Revenue | 125 |
| Loan | 40 | Expenses | 8 |
| Equity | 167 | Profit | 117 |

Both sheets balance. Subtract profit from equity. We get €50 in retained
earnings before closing. Put that alongside the bank, loan, revenue and
expenses. The five accounts balance too:

```text
    bank + expenses = loan + retained + revenue
         207 + 8    =   40 +    50    + 125
```

We have just reconstructed the books of a perfectly possible company.
It isn't ours.

The [year-end books](src/Books/YearEnd.agda) have €60 in retained
earnings, €120 in revenue and €13 in expenses. Profit was €107. If we
had kept the opening balances and knew that nobody had posted directly
to retained earnings, we could object to the €50. All we have in the
envelope is the two statements.

In [the previous chapter](GEOMETRY.md#why-the-financial-statements-work)
we took some pleasure in proving that **any** two balanced statements
like these fit exactly one set of five net balances. That theorem is
also a rather strong impossibility result. There is *nothing* we can
calculate from these figures that will catch a mix-up of this kind
without sometimes rejecting a perfectly good set of books.

What else should we put in the envelope?

## A third sheet that tells us nothing new

One obvious precaution is to send the €60 separately. That catches this
mistake. Now try a draft with €125 in revenue and €18 in expenses. Profit
is right, retained earnings are right, and two lines are still wrong.

We want to catch **any change to the net figures on one sheet**, even a
change to every line that leaves the sheet in balance. The balance sheet
can be wrong. So can the new sheet. We get no privileged copy of the
books. We do know which report each sheet purports to be.

Ask the bookkeeper to send this third report:

| Cross-check | EUR | Reading |
| --- | ---: | --- |
| Bank + expenses | 220 | Debit |
| Loan + revenue | 160 | Credit |
| Retained earnings | 60 | Credit |

Why would anyone add the bank balance to the expenses? Here is one
reason. The first two statements predict €207 + €8 = €215 on the first
line. We received €220. They predict €40 + €125 = €165 on the next. We
received €160. And they predict €50 where we received €60.

These are ordinary [groupings of accounts](REPORTS.md). We put the two
debit-normal accounts together, put the loan and revenue together, and
leave retained earnings alone. Every posting has exactly one destination.
The third sheet has its own trial balance: 220 = 160 + 60.

```agda
crossed = by do
  group "bank + expenses" DB ("bank" ∷ "expenses" ∷ [])
  group "loan + revenue"  CB ("loan" ∷ "revenue" ∷ [])
  group "retained"        CB [ "retained" ]
  end
```

Cover the third line of each sheet. The two remaining figures determine
it. Arrange the other figures in this order:

```text
    position         income           cross-check
    bank     207  +  expenses    8  ≠  bank + expenses   220
    loan      40  +  revenue   125  ≠  loan + revenue    160
```

On a good day the third pair is the sum of the first two. Given any
two pairs, addition or subtraction supplies the missing one. So a change
to just one sheet cannot pass. We can even afford to **lose** any one
sheet, provided we know which one we lost.

There is a curious difference between two ways of checking the mail.
Take the sheets two at a time. Is there a book that could have produced
this pair? Yes, three times. Is there a book that could have produced all
three? No. The check lives in the relation among **three** reports. No
two of them can independently answer even one [nonconstant question
about the book](GEOMETRY.md#even-a-yes-or-no-question-goes-through-the-components).

## The alarm leaves every suspect in the room

Run `agda -I src/Books/Controls.agda`. The [example](src/Books/Controls.agda)
files the two statements and the cross-check under their own charts:

```agda
module Alarm = Detect balanceSheet income crossed {{tt}}
three = Alarm.file december draft totals
```

Try these questions at the prompt:

```agda
does (Alarm.consistent? three)
Alarm.assuming three 0F "bank" "EUR"
Alarm.assuming three 1F "bank" "EUR"
Alarm.assuming three 2F "retained" "EUR"
```

Agda answers `false`, +212, +207 and +50. The last three questions
each set aside one sheet, numbered from zero. Here are the complete
answers in the accounts' normal readings:

| Set aside | Bank | Loan | Retained | Revenue | Expenses |
| --- | ---: | ---: | ---: | ---: | ---: |
| Balance sheet | 212 | 35 | 60 | 125 | 8 |
| Income statement | 207 | 40 | 60 | 120 | 13 |
| Cross-check | 207 | 40 | 50 | 125 | 8 |

For the first row we took the bank to be 220 − 8 and the loan to be
160 − 125. For the second we took expenses to be 220 − 207 and revenue
to be 160 − 40. The last row was our first reconstruction. Even if we
now found the opening entry and could establish the €60, we would still
have two possible companies.

Did we choose peculiarly unfortunate figures? Keep the two conventional
statements and add any three-line check that detects every single-sheet
error. **Every alarm leaves exactly three different possible books.**
No matter how large the discrepancy, we cannot rule out a single suspect
from the balances alone.

Here is the geometry behind that assertion. Draw a dot for each line
of two sheets and join the two destinations of each original account.
A [forest](GEOMETRY.md#put-the-accounts-on-the-edges) means at most one
book fits the pair. A connected graph means at least one does. Here
there are six dots and five edges. If we have a forest it must already
be connected: starting with six separate dots, each edge makes one
merger. **Uniqueness buys existence for free.**

We'll see below why detection requires a forest for every pair. So we
can discard whichever sheet we like and reconstruct a book. If two of
those reconstructions agreed, that one book would fit all three sheets:
each sheet survived at least one of the omissions. That contradicts the
alarm. This argument works for any three sheets whose pairwise graphs
are forests with one more dot than edge. See `Pair.tight`,
`Three.every-suspect` and `different` in [Redundancy](src/Pacioli/Redundancy.agda).

## One mistake costs two sheets of evidence

Suppose someone says the balance sheet is wrong. Someone else says the
income statement is wrong. Both agree we can trust the cross-check. So
far they agree on **one** sheet, which needn't settle the question.

Put a fourth sheet in the envelope. The same two people now agree on
**two** sheets. If those two determine the book, the two people must
reconstruct the same book. What if we can arrange this for every pair
of suspects?

| Promise | What must determine the book? |
| --- | --- |
| Recover after a known loss | The sheets we still have |
| Detect one unknown change | What remains after any one omission |
| Correct one unknown change | What remains after any two omissions |

For detection we assume that the intact collection determines the book.
Otherwise we could send nothing of interest and boast that nobody can
alter a figure. Under that assumption the last two rows are exact tests,
in both directions.

**Detection.** Suppose two books agree everywhere except on one sheet.
Substitute that sheet from the second book into the first mailing. We
have changed a figure and produced an entirely honest mailing from the
second book. No test can object. Conversely, if the surviving sheets
determine the book, they also determine what the remaining sheet must
say. An alteration cannot give an honest mailing.

**Correction.** The argument about two suspects proves sufficiency.
For necessity, suppose two different books agree on all the sheets that
both parties trust. Make up a single envelope to deceive them both:

| Put in the envelope | Take it from |
| --- | --- |
| Balance sheet | Second book |
| Income statement | First book |
| Everything else | Either book, since these sheets agree |

The first book could have suffered a change to the balance sheet. The
second could have suffered a change to the income statement. Every
sheet in the envelope is a genuine, balanced report. We couldn't
possibly have a procedure that always returns the right book.

The proof needs very little bookkeeping. A **fault hypothesis** names
the sheets we can still trust if a particular thing goes wrong. Perhaps
one clerk prepared three of the sheets. Perhaps two files went through
one faulty export. For any two hypotheses, look at the sheets **both**
leave intact. The same construction works: use the first book wherever
the first hypothesis requires it, and the second book everywhere else.
The second reader gets everything they require because the books agree
on the overlap. Include the case of comparing a hypothesis with itself.

[`Faults.correction`](src/Pacioli/Redundancy.agda) proves that recovery
from every such overlap is necessary and sufficient for correction.
`Faults.detection` compares each hypothesis only with an intact mailing.
Neither theorem requires the faults to be statistically independent.
We have to say which combinations we are promising to handle.

### Hamming distance counts pieces of paper

Richard Hamming's [*Error Detecting and Error Correcting Codes*](https://vtda.org/pubs/BSTJ/vol29-1950/articles/bstj29-2-147.pdf)
(1950, §5, table V) measures the distance between two messages by the
number of positions in which they differ. Here one position is a **whole
sheet**. One sheet can have three lines and the next four. They can
carry amounts in several currencies. A change to all of them on one
sheet still costs one.

Picture every possible honest envelope. At distance one, a single
change can take us straight to another honest envelope. At minimum
distance two, one change always takes us outside the honest envelopes,
but we might be one step away from two different originals. At minimum
distance three, no envelope is within one step of two originals.

This is an error-correcting code with a restriction that matters to a
bookkeeper. To make a new sheet we may group accounts and add them.
We may not, for example, multiply revenue by a convenient coefficient
or put half a posting on each of two lines.

For **three sheets and detection**, the survivors of any one omission
are a pair. For **four sheets and correction**, the survivors of any
two distinct omissions are again a pair. We can use exactly the same
design test in both cases:

> Draw the graph of every pair of sheets. None may contain a cycle.

`Three.exact` and `Four.exact` prove the equivalences, using a nonzero
amount to expose a cycle. The ordinary statements already give the
faithfulness needed for detection. The design test looks at account
names and their destinations. We can run it before the year begins.

## Why a second three-line check fails

Keep both conventional statements. Could we send a single extra sheet
with **all five accounts** and be done? Suppose the income statement
and the extra sheet disagree. Depending on which one we blame, the
balance sheet may be all we can agree to trust. Moving €1 from revenue
to retained earnings leaves it unchanged. No single extra sheet can
guarantee correction, however wide. We need at least two.

To find out how wide they must be, write A for bank assets, L for the
loan, K for retained earnings, R for revenue and X for expenses. Write
letters together when the accounts share a line. Here are the two
statements we insist on keeping:

```text
    position    A     L     KRX
    income      ALK   R     X
```

Take any extra sheet that can reconstruct the book together with either
statement. It has to separate **A, L and K**. Otherwise a transfer
between two of them disappears both on the extra sheet and on the
income statement. By the same argument it has to separate **K, R and X**
because the balance sheet pools them. So we need at least three lines.
Our cross-check attains the bound for detection.

With only three lines, K has to stand alone. Both triples need all
three lines. That leaves just two possible pairings, up to renaming:

| Check | First line | Second line | Third line |
| --- | --- | --- | --- |
| Crossed | AX: bank + expenses | LR: loan + revenue | K |
| Straight | AR: bank − revenue | LX: loan − expenses | K |

The minus signs come from reading a group of unlike accounts. The
report still adds their T-accounts. For instance, a debit of €207 and
a credit of €120 give a debit balance of €87.

Send both checks. The straight sheet reads €87, €27 and €60. Compare
the **first two rows** of our table of suspects:

```text
    blame position    212 − 125 = 87       35 −  8 = 27
    blame income      207 − 120 = 87       40 − 13 = 27
```

We still can't tell. Here is the change that takes us from the second
book to the first:

```text
    dr  bank       5 EUR          cr  revenue    5 EUR
    dr  loan       5 EUR          cr  expenses   5 EUR
```

Both choices pair each of those debits with one of the credits.
**All the smallest checks miss the very same movement.**
In the graph of the two different checks it goes round a square. K is
off by itself, recorded twice. We have met the [page allocator's
problem](GEOMETRY.md#four-doubtful-balances-one-missing-number) again.

```text
                     A
             AX ─────────── AR          K
              │              │          │
            X │              │ R        │ K
              │              │          │
             LX ─────────── LR          K
                     L
```

The [proof](src/Pacioli/Controls.agda) uses one unit. `triples` forces
the separations, `pairings` gives the two possibilities, and `blind`
exhibits one transaction invisible to every minimal check. The bound
in `TwoExtra.minimum` follows: each extra sheet needs at least three
lines, and they cannot both have three.

## The seventh line breaks the square

Split LX into L and X. Leave the rest of the straight check alone.

| Split check | EUR | Reading |
| --- | ---: | --- |
| Bank − revenue | 87 | Debit |
| Loan | 40 | Credit |
| Retained earnings | 60 | Credit |
| Expenses | 13 | Debit |

Each of the last three lines repeats a question we asked on a different
sheet. The balance sheet also says the loan is €40. The cross-check also
says retained earnings are €60. The income statement, though, says
expenses are €8. The first line follows from the other three on this
sheet: 40 + 60 − 13 = 87. We haven't asked the bookkeeper to measure
anything new.

Try to reconstruct the book from just the two controls. We have the
loan and expenses separately. Subtract them from the two crossed
totals to get revenue and bank. We also have retained earnings, twice.
The square is gone. And splitting a line cannot spoil any recovery we
could already do with the straight sheet: we can always add it back up.

Return to the three suspects. The first row predicts a loan of €35.
The third predicts retained earnings of €50. Only the second fits the
split check. What if the split check itself is wrong? Then the first
three sheets would agree. We already know they don't.

Here are the sharp costs for our five accounts, keeping the balance
sheet and income statement fixed. We count every line of each extra
balanced report, including its balancing line.

| Extra sheets | Guarantee against one changed sheet | Fewest extra lines |
| ---: | --- | ---: |
| 1 | Detect | 3 |
| 1 | Correct | Impossible |
| 2 | Correct | 7 (3 + 4) |

`OneExtra.minimum`, `OneExtra.insufficient` and `TwoExtra.minimum`
prove the lower bounds for one commodity. `three-lines` and `seven-lines`
check the constructions. One currency already suffices to defeat a bad
design. A good graph works for every currency separately.

The restriction to the two familiar statements costs something. If
we give up sending the income statement as such, these four triples
work:

```text
    A     L     KRX
    AR    LX    K
    AK    LR    X
    AX    LK    R
```

`WithoutIncome.corrects` checks them. We can reconstruct the income
statement, but nobody gets to open the envelope and read profit off a
line. That convenience accounts for the difference between twelve and
thirteen lines here. We have made no claim about the cheapest arbitrary
encoding of five numbers.

## The repair is itself a journal

In [Books.Controls](src/Books/Controls.agda) the design with six extra
lines fails `Six.Code.anyTwo?`. Replace `straight` by `split` and the
following declarations pass:

```agda
module Desk = Correct balanceSheet income crossed split {{tt}}
four = Desk.file december draft totals detail
module Mail = Desk.From four {{tt}}
```

The first `{{tt}}` asks Agda to check the **design**. The second asks
it to find an explanation of **this particular mail**. For each possible
suspect, take two surviving sheets, reconstruct a book if they fit, and
check the remaining trusted sheet against that book. There is no point
trying a different book for the same suspect. The two sheets we used
already determine it.

The search can succeed on perfectly good mail. In that case the omitted
sheet agrees with its reconstruction. The program reports no discrepancy.
Try these queries in the same session:

```agda
Clean.discrepancy
which
Mail.restore "retained" "EUR"
Income.daybook adjustment
Income.balances (draft ++ adjustment) "EUR"
```

We get `nothing` on the clean mail. On ours we get `"Income statement"`
and +60. Choose profit as the line to carry the other side of each
correction. The journal reads, with the spacing shortened:

```text
2026-12-31  Correct the income statement
  dr  revenue    5 EUR
  cr  profit     5 EUR
2026-12-31  Correct the income statement
  dr  expenses   5 EUR
  cr  profit     5 EUR
```

Revenue falls from €125 to €120. Expenses rise from €8 to €13.
Profit is debit-normal on [this chart](STATEMENTS.md#we-can-read-profit-with-the-income-accounts-covered-up),
so the two credits bring €117 down to **€107**. We append these entries
to the received income statement. Posting them to the company's original
journal would be a new mistake.

Only now do we look at the source journal. `survivors` verifies that
the other three sheets agree with it. Given that evidence, `recovers`
in [Recovery](src/Pacioli/Recovery.agda) proves every restored account
balance right, `flags` identifies exactly the sheet whose balances differ,
and `repaired` proves that the amended report agrees on **every line**
with a fresh projection. The result says nothing about the order of
postings, the gross columns or which invoice someone mishandled.

## Two mistakes can frame the balance sheet

Try two envelopes that fall outside our promise:

```agda
does (Desk.recover? mixed)
Framed.discrepancy
Framed.restore "bank" "EUR"
```

`mixed` contains the company's two correct statements and two checks
from empty books. Agda answers `false`. No single omission will do.

Now take the original envelope with the bad income statement still in
it. On the split check change the loan from €40 to €35 and expenses
from €13 to €8. It still balances. Go back to the first row of the
suspects table. That company could have sent exactly this income
statement, cross-check and split check.

Agda answers `just 0F` and +212. **It accuses the correct balance
sheet.** There really is a unique explanation involving at most one
bad sheet. It happens to be false.

## How many mistakes is one missing refund?

Here is a way to get into the same trouble with a single slip. We save
the two controls separately. Later, someone exports the journal to
prepare both financial statements. The export drops the €5 refund of
19 April. Nobody mistypes a number on any sheet.

| Figure | With the refund | Without it |
| --- | ---: | ---: |
| Bank | 207 | 212 |
| Revenue | 120 | 125 |
| Bank − revenue | 87 | 87 |
| Bank + expenses | 220 | 225 |
| Loan + revenue | 160 | 165 |

The split check groups bank and revenue. The refund is an internal
transfer on that sheet. Removing it changes no net figure there. The
crossed check separates them. Both its sums disagree with the new
statements.

```agda
MissingRefund.BySheet.discrepancy
MissingRefund.BySheet.restore "bank" "EUR"
```

The answers are `just 2F` and +212. The program has singled out the only
piece of paper left in the envelope that bears witness to the refund.
It proposes to correct **that** one.

Count sources instead. One export supplies the first two sheets. Each
control has its own source. [MissingRefund](src/Books/Controls.agda)
now proves two things about exactly the same design:

* `detects`: We can still detect any change confined to one source.
  If the export fails, both controls survive. If either control fails,
  both statements survive. Either pair determines the book.
* `ambiguous`: No procedure can always correct one faulty source. Our
  envelope fits both a company that made the refund and suffered a bad
  export, and a company that never made the refund and sent a bad
  cross-check. The two explanations agree on the split check, the one
  sheet they both trust.

We changed no arithmetic and added no information about the amounts.
We changed our account of how the pieces of paper came into being.
**That changed what we could prove about them.**

There are two senses of *independent* at work here. We called the
balance sheet and income statement independent because we could choose
either set of figures freely after seeing the other. Now ask someone
for an independent count of the cash in the till. We want them to be
able to get the answer without consulting the cashbook. We want them
to have **no freedom at all** about what answer will agree with it.
The figures should depend on one another. The witnesses should be able
to fail separately.

## What does double entry buy us?

Take the five individual net balances as five positions instead. The
trial balance catches any change to just one of them. It cannot locate
the mistake: any one account could absorb the difference. A debit to
one account and an equal credit to another take us straight to a
different balanced book. In Hamming's terms the minimum distance is two.

Now let a whole balanced transaction go missing. It can change several
balances at once. The trial balance has no complaint. If we print all
four sheets from the diminished book, neither does our new procedure.
We have to keep some record **on the other side of the possible loss**.

Ellerman [distinguishes](https://ellerman.org/wp-content/uploads/2014/11/DEB-MathTreatment-reprint.pdf)
(2014, pp. 487–488) the human advantages of unsigned debits and credits
from the mathematics shared with a complete system of signed accounts.
Every check in this chapter works in the signed system too. Changing
the reading of an account preserves whether two amounts agree there.
It preserves which sheets disagree and hence every distance we used.

There is another choice that looks algebraically just as innocent. We
can [calculate equity as a residual](FOUNDATIONS.md#equity-is-recoverable-the-explanation-of-equity-is-not)
or we can keep it and compare it with the residual. On correct books the
two arrangements tell us exactly the same thing. On damaged books they
give us different powers. One accepts every pair of figures. The other
can raise an objection.

That gives us two questions to ask of an account system. **Which
possible histories can we tell apart when the records are right?** And
**which mistakes would have to occur together to make one history pass
for another?** The first question led us to remove a repeated figure
from the allocator's books. The second gives us a reason to put one back.
