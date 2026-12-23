# pacioli

An Agda formalisation of David Ellerman’s mathematics of double-entry bookkeeping.
How can a debit to cash and a credit to revenue both record an increase?

Start with [Bookkeeping as syntax, accounting as semantics](FOUNDATIONS.md).
It follows a sale from T-accounts to the question of what evidence we need
to recognize a gain, and what posting the journal can erase.
[The balance sheet comes before the close](REPORTS.md) follows two
bookkeepers who close the same year. Why does a €5 refund leave them
€10 apart in both columns of equity?
[Between two balance sheets](STATEMENTS.md) follows the company into
January. Cash rises by €33, equity falls by €17 and the income statement
shows a loss of €5. Where did the other €12 go?
[What the closing entries remember](CLOSING.md) starts with a mistake
that gets both last year's profit and January's loss right. Why is the
bookkeeper trying to close €13 of revenue in a month with no sales?
[The geometry of missing information](GEOMETRY.md) compares two pairs
of reports. Both turn five accounts into two sets of three. Why can we
recover the company's books but lose track of who borrowed which page?
[Which statement is wrong?](REDUNDANCY.md) puts a third sheet in the
envelope. Every pair of sheets fits a perfectly good set of books. How
can we be certain that one of the three is wrong?

[What are we allowed to forget?](ACCOUNTS.md) makes the case for an account
system alongside a type system, from FIFO lots to borrowed pages.
[The buffer as custodian](CUSTODY.md) follows six bytes through Zig's buffered
I/O and asks when two parties can agree that a transfer took place.
[The books can balance forever](TIME.md) asks how a buffer can stay full
and still pay every debt, and what a writer needs to finish a short write.
[The write that sent nothing](RETRY.md) follows a lost reply. The customer
has all four bytes. Why do we need another call to free the last two slots?
[Inventory is a homotopy](HOMOTOPY.md) starts with two days at a warehouse.
Either day's business could leave the stock unchanged. Together they
can't. How much order can we forget if we want to keep the books tomorrow?

[What the past makes possible](DISTINCTIONS.md) derives an account from
the programs we want to keep running. Five balances settle every permission
question for a four-place buffer. How can printing a single bit on a receipt
require an unbounded counter even for a one-place buffer?

[Pacioli.agda](src/Pacioli.agda) re-exports the proof modules.

## Keep books in Agda

[Pacioli.Journal](src/Pacioli/Journal.agda) is a separate, opt-in module.
Each transaction has to balance in every commodity before Agda accepts it.
You write the postings; Agda computes the proof.

```agda
open import Books.Chart

sale : Entry
sale = transaction "2026-01-12" "Consulting invoice, net of fees" do
  dr "assets:bank"        97 "EUR"
  dr "expenses:fees"       3 "EUR"
  cr "income:consulting" 100 "EUR"
  end
```

Start with [the chart](src/Books/Chart.agda). Give each account a unique name
and a normal reading (`DB` for debit balance, `CB` for credit balance). A posting
can go on either side. Names match exactly, including case and colons. Amounts
are unsigned whole counts: use a unit like `EUR-cent` for fractional currency.

Keep transactions in a `Journal` like [January](src/Books/January.agda), then
combine journals with `++` as in [Books.agda](src/Books.agda). Entries post in
list order. Dates and descriptions are text. The example includes balance
assertions you can check against a bank statement.

After setup, run `agda -I src/Books.agda` and enter these expressions at the
prompt, one at a time:

```agda
balance books "assets:bank" "EUR"
balances books "EUR"
register books "assets:bank" "EUR"
```

The register shows date, description, change and running balance. Try changing
97 to 98 in January and run `agda src/Books.agda`. If Agda reports a missing
`BalancedEntry`, check the named transaction for typos and compare debits with
credits separately for each unit.

## Group accounts and close the year

[Pacioli.Reports](src/Pacioli/Reports.agda) adds reports to the journal
language. Give every account exactly one home:

```agda
open import Pacioli.Reports
open import Books.Chart using (studio)
open import Books using (books)

activity : Report studio
activity = by do
  group "assets"   DB ("assets:bank" ∷ "assets:cash" ∷ [])
  group "opening"  CB [ "equity:opening" ]
  group "earnings" CB ("income:consulting" ∷ "expenses:fees" ∷ [])
  end

module Activity = View activity

period : Activity.Journal
period = Activity.project books
```

Run `agda -I src/Books/Reports.agda` and try:

```agda
Activity.register period "assets" "EUR"
Activity.turnover period "assets" "EUR"
Activity.balance period "assets" "EUR"
Maybe.map Detail.daybook adjustment
```

The €40 ATM withdrawal stays in the register with a change of zero.
Assets show `637 // 40`, a balance of €597. [The last query](src/Books/Reports.agda)
shows how to reconcile the January and February balances using only
transfers within a group.

In [Books.YearEnd](src/Books/YearEnd.agda), `operating then balanceSheet`
composes two reports. `project` reads the journal on the smaller chart.
`closing` writes entries for the original chart, carrying each group's net
balance to its first member. Run `agda -I src/Books/YearEnd.agda` and
compare `daybook detailed` with `Operating.daybook grouped`.

## Prepare the income statement and balance sheet together

[Pacioli.Statements](src/Pacioli/Statements.agda) uses one [layout](src/Books/Statements.agda)
for both statements. Give each line a role: `asset`, `liability`, `capital`,
`revenue` or `expense`. Split the journal into what came before the period
and what happened during it. The label is for display only.

```agda
module Annual = ForPeriod layout "2026" opening operations
```

Run `agda -I src/Books/Statements.agda` and try:

```agda
Annual.report "EUR"
January.report "EUR"
January.Lines.register January.movements "Retained earnings" "EUR"
```

`report` prints the income statement, changes in equity and the opening
and closing balance sheets side by side. `figures` returns the numbers.
Agda proves that **opening equity + direct equity changes + profit =
closing equity**. The register traces January's €12 direct change to a
dividend. [The chapter](STATEMENTS.md) shows how to carry December's
balance sheet forward without replaying the year.

## Check a close without replaying the year

In [Books.Closing](src/Books/Closing.agda), `summary` holds just the
three income figures. Run `agda -I src/Books/Closing.agda` and try:

```agda
does (Pair.audit? summary profit-only)
does (Pair.audit? summary compound)
daybook (Pair.fromIncome "2026-12-31" "Close to retained earnings" summary)
Sheet.reopen december compound "retained" "EUR"
```

Both proposals transfer €107 to retained earnings. Only `compound` clears
revenue and expenses. [Pacioli.ClosingEntries](src/Pacioli/ClosingEntries.agda)
generates the close from the income statement alone. With the balance
sheet and a valid close, we can recover every pre-close net balance,
including the €60 in retained earnings.

## Find out what two reports miss

Give [Pacioli.CrossCheck](src/Pacioli/CrossCheck.agda) two reports on
the same chart. It can audit the design before you post a single entry.
Run `agda -I src/Books/Pairing.agda` and try:

```agda
Loans.ambiguous
Loans.recommended
Loans.explain "Ada:A" "page"
Company.Detailed.recommended
```

The [loan reports](src/Books/Pairing.agda) leave four balances in doubt.
Keeping just `Ada:A` settles all four. `explain` prints a journal that
changes `Ada:A` without moving either report's net balances. For the
company, keeping consulting, sales and fees alongside the two statements
lets us recover all eight original balances. [The chapter](GEOMETRY.md)
shows why no smaller selection works.

## Find and repair a wrong statement

[Books.Controls](src/Books/Controls.agda) starts with a draft income
statement that balances but overstates profit by €10. Run
`agda -I src/Books/Controls.agda` and try:

```agda
does (Alarm.consistent? three)
which
Income.daybook adjustment
Income.balances (draft ++ adjustment) "EUR"
```

With one extra report we can detect the discrepancy. With two,
[Pacioli.Recovery](src/Pacioli/Recovery.agda) can identify the altered
sheet and write two entries that bring profit back to €107. The repair
assumes at most one sheet has wrong net balances. [The chapter](REDUNDANCY.md)
shows how two mistakes can make the correct balance sheet look wrong.

## Read the same trades three ways

[Books.Trades](src/Books/Trades.agda) contains the trades and rate snapshots.
[Books.Exchange](src/Books/Exchange.agda) supplies the notation. Write the
quantity and the **price per ETH** once:

```agda
split : List Trade
split = do
  on "2025-01-10" buy  2 ETH at 1000 EUR
  on "2025-03-15" buy  3 ETH at 1500 EUR
  on "2025-06-12" sell 4 ETH at 1300 EUR
  end
```

The wallet register shows **one sale**. The FIFO statement shows **two
matches**: all of January's purchase and two units from March. The remaining
unit keeps its March date and price. List order decides which lot goes first,
even on the same day. Dates select rates by exact match.

Run `agda -I src/Books/Trades.agda` and try:

```agda
register (journal split) "wallet" "ETH"
missingRates rates split
statement rates split
statement with-march split
report with-march split
```

The first snapshot lacks the March rate. You can still see January's gain
of 6,200 SEK. Supply March's quote and the second match shows a loss of
5,900 SEK, leaving **300 SEK** net. `statement` prints kronor; `report`
returns the open lots and the exact gain in öre for further calculations.
`missingRates` lists each missing date once. Try `missingRates rates trades`
on the [smaller example](FOUNDATIONS.md#a-sale-needs-two-readings): its
March lot is untouched, so nothing is missing.

How much money did we need **before** trading? Try:

```agda
balance (journal split) "wallet" "EUR"
minimumOpening (journal split) "wallet" "EUR"
```

Net spending was €1,300. We needed **€6,500** to pay for both purchases
before the sale brought in €5,200. `minimumOpening` finds the least extra
stock that keeps a register nonnegative. It uses list order and the
account's normal reading. Each transaction clears as a unit, even if it
posts to the same account twice.

The example uses positive whole ETH quantities, whole euro prices and
invented rates in öre per euro. It excludes fees and makes no network
requests. The journal accepts negative balances. FIFO refuses to match a
sale when the lots on hand cannot cover it.

## Setup

Enter the development shell:

```sh
nix develop
```

Type-check the proofs and sample books:

```sh
make
```
