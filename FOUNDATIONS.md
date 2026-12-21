# The Pacioli group and the double-entry method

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

## Reading Ellerman

- [The Mathematics of Double Entry Bookkeeping](https://ellerman.org/wp-content/uploads/2012/12/DEB-Math-Mag.CV_.pdf) (1985), pp. 228–231. T-terms, encoding, decoding and posting.
- [Double Entry Multidimensional Accounting](https://ellerman.org/wp-content/uploads/2012/12/Omega-DEB.CV_.pdf) (1986), pp. 16–18. Mixed balances and valuation of property accounts.
- [On Double-Entry Bookkeeping: The Mathematical Treatment](https://ellerman.org/wp-content/uploads/2014/11/DEB-MathTreatment-reprint.pdf) (2014), pp. 486–488. Unsigned entries, the two isomorphisms and the DSU/SSS distinction.
