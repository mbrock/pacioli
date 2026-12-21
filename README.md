# pacioli

An Agda formalisation of David Ellerman’s mathematics of double-entry bookkeeping.
How can a debit to cash and a credit to revenue both record an increase?

Start with [Bookkeeping as syntax, accounting as semantics](FOUNDATIONS.md).
It follows a sale from T-accounts to the question of what evidence we need
to recognize a gain, and what posting the journal can erase.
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

[Books.Trades](src/Books/Trades.agda) records one ETH per trade, in whole
euros. The list determines FIFO order. Dates are exact lookup keys, not a
sorting instruction. The same list produces a balanced property journal
and a gain calculation that asks for dated exchange rates.

Run `agda -I src/Books/Trades.agda` and try:

```agda
register (journal trades) "wallet" "ETH"
report rates trades
report rates sold-out
report with-march sold-out
```

The register ends at 1 ETH. The first sale realizes 1,630,000 öre (16,300 SEK)
and leaves the March lot open. Selling that lot too needs the missing March
quote. Supply it and the two sales net 4,550 SEK. The example uses invented
rates in öre per euro and excludes fees and partial lots. It makes no network
requests. See [the calculation](FOUNDATIONS.md#a-sale-needs-two-readings).

## Setup

Enter the development shell:

```sh
nix develop
```

Type-check the proofs and sample books:

```sh
make
```
