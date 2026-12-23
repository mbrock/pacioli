# Bookkeeping as syntax, accounting as semantics

What does a journal entry say? What entitles us to write it? And which
questions can we still answer once we have posted it and thrown the journal
away? These are different questions. The first takes us from T-accounts to
the accounting equation. The second takes us outside the books. The third
gives us a way to say precisely what a set of books is complete **for**.

## Two increases can balance

In [our example](src/Pacioli/Examples.agda), a business makes a cash sale for 10 dollars.
The bookkeeper debits cash and credits revenue. **Both balances increase by 10 dollars.**
How can these entries cancel in the books if both increases are real?

| Account | Debit | Credit | How to read the change | Change |
| --- | ---: | ---: | --- | ---: |
| Cash | 10 | 0 | Debit less credit | +10 |
| Revenue | 0 | 10 | Credit less debit | +10 |
| Total | 10 | 10 | | |

The total compares debits with credits. The last column asks how much each
balance changed. In David Ellerman’s formulation, we can check the first
without choosing how to read any of the balances.

## Reversal gives inverses before we choose signs

Write `[d // c]` for a **T-term** with an unsigned debit on the left and an
unsigned credit on the right. To add two terms, add debits to debits and credits
to credits. To compare them, compare their **cross-sums**:

```text
[a // b] + [c // d] = [a + c // b + d]
[a // b] ≈ [c // d]   exactly when   a + d = c + b
```

For instance, `[7 // 5] ≈ [2 // 0]`. The pairs record different gross amounts,
but they are equal in the **Pacioli group**, Ellerman’s name for the group of
differences. [Core](src/Pacioli/Core.agda) keeps the pairs and equips them with
this equality, `_≈ᵀ_`. We can still inspect the two entries of a representative.

Any `[x // x]` is a **zero-term**, including the `[10 // 10]` from the sale.
This gives us an inverse using addition alone:

```text
[7 // 5] + [5 // 7] = [12 // 12] ≈ [0 // 0]
```

Reversal exchanges two inverses. Nothing in the additive group singles out
which one should mean +2. Ellerman stresses *unsigned* because double entry
dispenses with positive signs just as thoroughly as it dispenses with negative
ones. Debit and credit name sides.

**Reduction** keeps the same group element. For natural numbers we remove
the smaller entry from both sides: `[7 // 5]` becomes `[2 // 0]`. The sides
are now disjoint: their minimum is zero. [Reduction](src/Pacioli/Reduction.agda) states the extra
assumptions needed for its construction and proves that it preserves the
group element and produces disjoint entries. The group laws need no minimum
or subtraction operation on amounts.

## A completion specifies a map into the group

Let $M$ be a cancellative commutative monoid of amounts, written additively,
and let $P(M)$ be its Pacioli group. There are two ways to enter an amount on
one side of a T-account. There are also two corresponding ways to read a
T-account of natural numbers as a signed integer. Keep the directions apart:

| Orientation | Embed an unsigned amount into the group | Read an account as an integer |
| --- | --- | --- |
| Debit | `x ↦ [x // 0]` | `[d // c] ↦ d − c` |
| Credit | `x ↦ [0 // x]` | `[d // c] ↦ c − d` |

Cash is a **debit-balance** account and revenue a **credit-balance** account.
These labels tell us which reading to use, even if a balance happens to be
negative. Each reading sends its matching entry of 10 to +10. Apply the debit
reading uniformly instead and the same sale gives +10 for cash and −10 for
revenue, a signed sum equal to zero.

The distinction matters when we call this a **group completion**. In the
universal property, we specify a group *and* a map from $M$ into it. Given a
monoid homomorphism $f$ from $M$ to an abelian group, we ask for a unique group
homomorphism extending $f$ along the specified map. Here is what that choice
does to the answer:

```text
Debit embedding:    [d // c] ↦ f(d) − f(c)
Credit embedding:   [d // c] ↦ f(c) − f(d)
```

Why unique? Every `[d // c]` is the sum of `[d // 0]` and the reverse of
`[c // 0]`. The debit embedding therefore forces the first formula. Equality
of cross-sums makes it independent of the representative, and componentwise
addition makes it a homomorphism. Reversing the account gives the other
formula and exchanges the two embeddings.

Ellerman himself takes the credit map in his [2025 treatment, pp. 16–17](https://www.mdpi.com/2673-9321/5/1/10),
observing that the debit map works equally well. **Our convention is to name
the Pacioli group first and make the orientation explicit when it matters.**
The universal property holds for either choice. Its uniqueness clause applies
*after* the choice.

There is a separate question of generality. The Grothendieck construction
also works without cancellation: one allows a common extra summand on both
sides of the cross-sum equation. In that setting the map from amounts need
not be injective. Here cancellation lets us drop that summand and makes both
maps embeddings.

In [Core](src/Pacioli/Core.agda), `embed DB` and `embed CB` are the two
embeddings. [Completion](src/Pacioli/Completion.agda) proves `extend-hom`,
`extends` and `unique` for either orientation. [Integers](src/Pacioli/Integers.agda)
identifies `readℤ` with this unique extension of the inclusion of natural
numbers into the integers. Both `readℤ` and its [vector counterpart](src/Pacioli/Vectors.agda)
`readVector` are group isomorphisms for each orientation.

## A ledger encodes an equation

Suppose the opening balance sheet says **Assets = Liabilities + Equity**,
with amounts 100, 40 and 60. Encode the left side by the debit embedding
and the right side by the credit embedding:

```text
  Assets      Liabilities     Equity
[100 // 0]  +  [0 // 40]  +  [0 // 60]  =  [100 // 100]  ≈  [0 // 0]
```

The equation holds exactly when the sum is a zero-term. Ellerman calls this
an **equational zero-term**. The ledger keeps its named summands. If we kept
only the group element zero, we could never recover the balance sheet.

Now borrow 20 in cash. The change is a **transactional zero-term**. Posting
adds corresponding accounts:

| | Assets | Liabilities | Equity | Total |
| --- | --- | --- | --- | --- |
| Opening ledger | `[100 // 0]` | `[0 // 40]` | `[0 // 60]` | `[100 // 100]` |
| Loan | `[20 // 0]` | `[0 // 20]` | `[0 // 0]` | `[20 // 20]` |
| Closing ledger | `[120 // 0]` | `[0 // 60]` | `[0 // 60]` | `[120 // 120]` |

A **journal** lists transactions. **Posting** the journal preserves the
equation because each transaction adds zero to the total. A **trial balance**
checks that the ledger’s debit and credit totals agree. It cannot tell us
whether we credited the right account.

To decode, assign each account to a side of the equation. Read the left through
the debit isomorphism and the right through the credit isomorphism. The closing
ledger gives `120 = 60 + 60`. Move liabilities to the left and use the debit
reading for them: `120 − 60 = 60`. The entries have not changed. Any partition
gives a true equation; the original classification tells us which one we meant.

This is why Ellerman distinguishes **double-sided accounts with unsigned
numbers (DSU)** from **single-sided accounts with signed numbers (SSS)**.
Both can record the loan and preserve the equation. Counting the accounts
affected by the loan cannot distinguish the two methods.

[Accounting](src/Pacioli/Accounting.agda) captures the common algebra:
`Balanced` says a row totals zero, `Tx` pairs a row with that proof, and
`post` adds two such rows. [Ledger](src/Pacioli/Ledger.agda) proves that an
equation holds exactly when its encoding balances. `postJournal` takes a
ledger and a list of transactions and returns another balanced ledger.
`decode-balanced` works for any classification, including one chosen after
posting. `trialBalance?` checks raw entries without needing a classification.

## Property accounts can precede prices

The cross-sum test works componentwise. In Ellerman’s [Chapter 6, equations
6.9–6.10](https://ellerman.org/wp-content/uploads/2024/06/CHAP_6.pdf), each vector
records quantities of cash, output and input, in that order:

```text
    Assets      = Liabilities  +    Equity
(9700, 40, 20)  = (9200, 0, 0) + (500, 40, 20)
        14,500  =        9,200 +         5,300
```

The first line of figures is **property accounting**. The second is **value
accounting** at prices `(1, 100, 40)`. Changing prices changes the valuation
without changing the property ledger.

For nonnegative integral prices `p`, we can value each side separately:
`[X // Y] ↦ [p · X // p · Y]`. This keeps us in double-sided accounts.
[Valuation](src/Pacioli/Valuation.agda) implements this as `unsignedValuation`.
The other route reads the signed vector first, then takes the dot product.
For the debit reading the comparison is `p · X − p · Y = p · (X − Y)`.
The theorem `read-valuation` proves agreement for either reading.

## A complete system can use single-sided accounts

There are two ways to tell the story of the loan. A bookkeeper writes a
debit of 20 and a credit of 20. A programmer adds the signed row `(20, −20, 0)`
to `(100, −40, −60)`. Both update the same equation. A nonzero change to just
one coordinate could not preserve it, whatever notation we used. The signed
system has its own check: sum the changes and test for zero.

Ellerman calls the usual comparison with incomplete records a “false
comparison” ([2014, pp. 487–488](https://ellerman.org/wp-content/uploads/2014/11/DEB-MathTreatment-reprint.pdf)).
The single side in SSS means one signed amount **per affected account**.
In contrast, a cashbook might show a receipt of 20 and say nothing about
whether the business borrowed it, earned it or received it from an owner.
Adding a second column to that cashbook would not answer the question.

This distinction also helps us read two mathematical traditions together.
Cruz Rambaud, García Pérez, Nehmer and Robinson start from signed balance
vectors. They discuss T-diagrams and the information lost in passing to the
Pacioli group on pp. 53–55 of *Algebraic Models for Accounting Systems*.
Ellerman objects (2014, note 14) that forming pairs of **integers** misses
the point of obtaining inverses from unsigned amounts. For the algebra of
net balances the two constructions give isomorphic groups. For explaining
how a bookkeeper can work entirely without signed numbers, the starting
material matters.

There is a useful test of the translation. Translate the opening ledger and
each transaction separately, then add signed amounts. Or post the journal
first and translate once. [Ledger](src/Pacioli/Ledger.agda) proves the same
answer account by account, commodity by commodity, for any classification
(`decode-postJournal`). This is a claim about **running a journal**. It
doesn't let us reconstruct its lines from the result. A reversal restores
a balance; it adds another event to the history.

## Equity is recoverable. The explanation of equity is not.

Ellerman's example of incomplete books is a business that ignores equity.
There is a puzzle here. On the space of valid three-term balance sheets,
forgetting equity is an isomorphism:

$$
\{(a,l,e)\in G^3\mid a=l+e\}\;\cong\;G^2,
\qquad (a,l)\longmapsto(a,l,a-l)\quad\text{on the way back.}
$$

We lose no information about **that balance sheet**. We do lose a check if
we always fill in equity as the residual. Any pair of numbers passes. The
interesting question is whether the change in net assets agrees with what
we can independently establish about the period.

Suppose cash increases by 100 and nothing else changes on the asset or
liability side. Consider three possible histories:

| History | Change in equity | Profit | Revenue |
| --- | ---: | ---: | ---: |
| Owner puts in 100 | 100 | 0 | 0 |
| Earn 100 | 100 | 100 | 100 |
| Earn 150 and spend 50 on expenses | 100 | 100 | 150 |

Even keeping aggregate equity does not distinguish these histories. Keeping
profit as well still leaves the last two indistinguishable. This is why we
keep temporary accounts and why it matters what survives closing. When
only owner contributions and distributions go directly to equity, we can
reconcile two accounts of the same change:

$$
\Delta(A-L)=\text{contributions}-\text{distributions}
              +\text{revenue}-\text{expenses}.
$$

The left asks what we have, net of what we owe. The right asks what happened.
Agreement is evidence to the extent that we established the two sides
independently. A fabricated sale can pass a trial balance.

[Which statement is wrong?](REDUNDANCY.md) asks how to keep that check
when the reports themselves can go astray. Two ways of keeping the same
information on correct books can catch quite different mistakes.

[The balance sheet comes before the close](REPORTS.md) works this out on
a set of books. Grouping retained earnings, revenue and expenses lets us
read the equity figure today. To carry it into next year we can also write
closing entries. Two ways of doing that agree on every operating balance
and disagree on the gross debits and credits.

[Between two balance sheets](STATEMENTS.md) gives a converse. Keep both
positions and the income statement for the intervening period. Together
they determine the net movements in assets, liabilities, permanent equity,
revenue and expenses. In particular, the change in total equity less
profit tells us how much went directly to permanent equity. The statements
alone can't tell us whether a net debit there came from a dividend, a
closing transfer or several offsetting entries.

[What the closing entries remember](CLOSING.md) starts from the other
end. Choose which accounts carry the balance sheet forward. Which report
goes to zero at the close and, together with the balance sheet, tells us
every net balance we had before it? Among groupings of the five roles
there's exactly one answer: the income statement.

## The wheat grows while the books stand still

A farmer counts 150 bushels where the books show 100. Suppose we establish
that the additional 50 are new growth and adopt a policy of recognizing it
at the count. In a property ledger we might debit inventory 50 bushels and
credit growth 50 bushels. The entry balances. The quantity of wheat on the
farm increased. **Balance is a constraint on the description, not a law of
conservation of wheat.**

Fix a boundary, an account classification and a valuation. On the group of
balanced signed changes $T=\ker\sum$, change in net assets gives another
homomorphism $\omega:T\to G$ when valuation is additive. Borrowing principal
lies in $\ker\omega$; recognized growth at a positive price need not. The
quotient $T/\ker\omega$ sees exactly the attainable changes in net worth.
It cannot tell an owner contribution from a profit. Nor does it classify
causes: an exchange can realize a gain, and a storm can leave the enterprise
fully compensated. Choosing the enterprise boundary matters even for a
simple transfer between two subsidiaries.

Keep quantity and price separate. For quantities $q$ and prices $p$,

$$
\Delta(p\cdot q)=p\cdot\Delta q+\Delta p\cdot q+\Delta p\cdot\Delta q.
$$

When wheat grows, the input to valuation changes. When its price moves,
the map changes. When policy changes, we may choose a different map or
recognize its result at a different time. The fixed-price theorem above
does not authorize us to move a price from one date to another.

## What entitles us to post an entry?

Here is a proposed semantics, beyond the algebra proved above. Let $w$ and
$w'$ describe the world before and after an event, including any relevant
history. Let $I_P$ give the books called for by policy $P$, in a setting
where that interpretation is determinate. A candidate entry $j$ should make
the following two ways of arriving at the new books agree:

$$
\operatorname{post}(I_P(w),j)=I_P(w').
$$

In practice we seldom have $w$ in hand. We have evidence $\Gamma$. We want
to distinguish three judgments:

| Judgment | What would establish it? |
| --- | --- |
| The entry balances | A calculation on its postings |
| The evidence justifies this treatment under this policy | A derivation from documents, observations and rules |
| The books adequately describe the enterprise | Reconciliation with evidence about the enterprise, including omissions |

A closing transfer can follow from the books and a rule. A depreciation
charge might follow from a schedule, an earlier estimate and the passage of
time. No amount of deduction from last month's ledger establishes today's
harvest. Even a count establishes quantity more directly than cause: the
old count could have been wrong. A proof assistant can check what follows
from an observation without certifying that the observer told the truth.

The storm is an event in the world. Asking for the damage assessment is an
effect of the accounting computation. Writing down an impairment is a third
act. Keeping these distinct lets us ask which procedures need contact with
the world and which can run entirely inside the books.

## A sale needs two readings

Consider a single asset traded for euros, with gains reported in Swedish
kronor. Use one ETH per lot, no fees, FIFO in journal order and invented
rates. This is a calculation under an explicit policy, not tax guidance.

| Date | Event | SEK per EUR | SEK equivalent |
| --- | --- | ---: | ---: |
| 10 January | Buy for €1,000 | 11.20 | 11,200 |
| 15 March | Buy for €1,500 | 11.50 | 17,250 |
| 12 June | Sell for €2,500 | 11.00 | 27,500 |

FIFO selects January. The gain is 27,500 − 11,200 = **16,300 SEK**.
Translating the €1,500 difference at the June rate gives 16,500 SEK. That
calculation quietly reprices January's cost in June. A later conversion of
the actual euros at a bank is yet another event, with its own terms.

The sale can be recorded before we have either reference rate. In the
property books, an exchange account takes the opposite side of each leg:
one ETH leaves the wallet and €2,500 enters it. The trading account keeps
the two commodities distinct. We never assert that one ETH equals 2,500
euros in the group of quantities.

For the gain we can first construct a computation that asks for January's
and June's rates. A handler supplies answers from a particular snapshot.
Without January's rate we have an open question, not a zero cost. Without
March's rate we can still compute this sale. Without an acquisition we have
a different problem altogether: no rate can supply the missing lot.

[FIFO](src/Pacioli/FIFO.agda) gives this effect a small syntax. A `Reading A`
either returns an `A` or asks for a quote and says how to continue once it
arrives. This is the free monad for that one operation. Binding a computation
extends its continuations without supplying any answers. `run` interprets the
requests against a snapshot and stops at the first unanswered date.
`gain-agrees` proves that two snapshots agreeing on the acquisition and sale
dates give the same result for that lot, even when an answer is missing.
The inventory calculation runs before the handler, so a missing quote cannot
hide a sale with no lot behind it.

Now let one sale draw on several purchases, as in the `split` history in
[Books.Trades](src/Books/Trades.agda). How many transactions took place?
The exchange executed one sale. The wallet register has one entry for it.
FIFO supplies two matches, each with its own cost and acquisition date.
They share a disposal date. The unsold remainder keeps its place in the
queue. These matches explain the entry without posting the sale twice.

In general, the next question a `Reading` asks can depend on the previous
answer. Here the dates depend only on the matches. We can therefore list
all missing observations before valuing anything, or value one match while
another waits for evidence. `total-agrees` extends the single-match result
to any list of matches: agreement on their dates suffices for agreement on
the total. A rate needed only to value unsold stock cannot affect realized
gain.

An observation has a subject, a date it applies to, a source and a time at
which we obtained it. A correction published tomorrow can change today's
best reconstruction of last year without changing what we knew when we
filed. Keeping the observations used by a report lets us reproduce it.
Choosing which publication to use on a holiday, or whether to use a bank's
execution price instead, belongs to policy. A lookup should not silently
make those decisions.

## Completeness is relative to a question

Let $R:H\to B$ record histories and $Q:H\to X$ ask a question. Call the
record adequate for $Q$ when there is a way to answer from the record alone:

$$Q=\bar Q\circ R.$$

One counterexample suffices to refute adequacy: find two histories with
the same record and different answers. Hold rates fixed at 11 SEK per EUR
and interchange the purchase prices above. Before selling, both wallets
contain two ETH and have spent €2,500. Even the gross debit and credit totals
agree. After the same sale, FIFO reports 16,500 SEK in one history and
11,000 SEK in the other. No function of those aggregate balances can return
both answers. [Books.TradeChecks](src/Books/TradeChecks.agda) proves this impossibility
for the two-account exchange journal (`no-fifo-from-totals`), even if we only
require correct answers on histories with a resolved gain. A queue of open
lots retains a distinction that addition erases.

This gives us a test for a proposed accounting abstraction: **can we still
interpret the next event?** Summing balances within reporting classes
commutes with addition, so we can post and then aggregate or aggregate and
then post. It need not preserve permission to act. Two bank accounts with
100 between them may or may not allow a withdrawal of 80 from the first.

The companion essay [What are we allowed to forget?](ACCOUNTS.md) makes
this test precise. Even a record containing today's answer may fail as a
starting point for tomorrow. [Adequacy](src/Pacioli/Adequacy.agda) compares
histories under every common continuation; `cannot-resume` applies the test
to FIFO.

Cruz Rambaud and colleagues distinguish allowable balances and transactions
(pp. 74–76) and model reports by quotients (pp. 97–102). For a map of
accounts $f$, write $(f_*b)(r)=\sum_{f(a)=r}b(a)$.
[Reporting](src/Pacioli/Reporting.agda) proves the functorial laws:
$(g\circ f)_*=g_*\circ f_*$ and the identity leaves both columns alone.
[Reconciliation](src/Pacioli/Reconciliation.agda) identifies what the net
report forgets. Two ledgers give the same net report exactly when transfers
inside its groups can reconcile their balances. We can even [write the
transfers in the journal](REPORTS.md#a-witness-to-equality-can-go-in-the-daybook).

To interpret histories we also need ordered composition, possible failure
and, sometimes, requests for evidence. A useful research direction is to
interpret paths of events as computations $S\to M(S)$ and ask which reports
respect that composition. The balance group is one interpretation among
several.

## Reading the sources

- Ellerman, [The Mathematics of Double Entry Bookkeeping](https://ellerman.org/wp-content/uploads/2012/12/DEB-Math-Mag.CV_.pdf) (1985), pp. 228–233. T-terms, encoding, posting and alternative recording methods.
- [Double Entry Multidimensional Accounting](https://ellerman.org/wp-content/uploads/2012/12/Omega-DEB.CV_.pdf) (1986), pp. 16–18. Mixed balances and valuation of property accounts.
- Ellerman, [On Double-Entry Bookkeeping: The Mathematical Treatment](https://ellerman.org/wp-content/uploads/2014/11/DEB-MathTreatment-reprint.pdf) (2014), pp. 486–488, 492 and notes 11, 14–15. DSU, SSS, closing and the critique of the balance-vector treatment.
- Cruz Rambaud, García Pérez, Nehmer and Robinson, [Algebraic Models for Accounting Systems](https://doi.org/10.1142/7445) (2010), chapters 3–5. See especially the canonical epimorphism (p. 111) and iterated quotients (p. 117).
- Ozawa, [The Pacioli Group and the Balance Module](https://aea-j.org/wp/wp-content/uploads/2020/02/aeaj_info/000_Accounting_Research_Letters_Keito_Ozawa.pdf) (2025), theorem 3.1. The isomorphism concerns classes of terms, not raw journal histories.
