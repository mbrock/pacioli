# pacioli

An Agda formalisation of David Ellerman’s mathematics of double-entry bookkeeping.
How can a debit to cash and a credit to revenue both record an increase?

Start with [Bookkeeping as syntax, accounting as semantics](FOUNDATIONS.md).
It follows a sale from T-accounts to the question of what evidence we need
to recognize a gain, and what posting the journal can erase.
Continue with [What are we allowed to forget?](ACCOUNTS.md) for the case
for an account system alongside a type system, from FIFO lots to borrowed pages.
[The buffer as custodian](CUSTODY.md) follows six bytes through Zig's buffered
I/O and asks when two parties can agree that a transfer took place.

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

## Read the same trades two ways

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

The example uses positive whole ETH quantities, whole euro prices and
invented rates in öre per euro. It excludes fees and makes no network
requests. The journal records changes from zero, so a negative euro balance
shows net spending. Only FIFO checks whether you had enough ETH to sell.

## Setup

Enter the development shell:

```sh
nix develop
```

Type-check the proofs and sample books:

```sh
make
```
