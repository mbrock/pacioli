# The books can balance forever

At the end of every shift we photograph a four-byte buffer. We can see
every cell and both cursors. We have all the photographs, starting with
the one we took when we handed the buffer over to the night staff.

```text
                 handover    midnight    8 a.m.    4 p.m.    midnight    …
    storage        abab        abab       abab      abab        abab
    seek              0           0          0         0           0
    end               4           4          4         4           4
```

**Has the customer received the first `a` yet?**

One crew waits every shift. Another waits on alternate shifts. On the
intervening shifts it delivers `ab`, moves the remaining `ab` to the
front and accepts a fresh `ab` at the back. Here are the second crew's
books. The last column follows the obligation we handed over.

| Shift | Delivered | Received | Owed at close | Still owed from handover |
| ---: | --- | --- | --- | --- |
| 0 | ∅ | ∅ | `abab` | `abab` |
| 1 | `ab` | `ab` | `abab` | `ab` |
| 2 | ∅ | ∅ | `abab` | `ab` |
| 3 | `ab` | `ab` | `abab` | ∅ |

The photographs agree forever. So do the net postings and even the
requirements for free space. One crew pays every obligation it ever
incurs. The other never pays the first one. [Shifts](src/Pacioli/BufferTime.agda)
constructs both schedules and proves these claims.

We could keep a much smaller record. **One bit about each shift suffices
to tell whether every debt eventually clears.** To make that possible we
need a law about how the crew works. To compute the same bit for a firm
from the reports of its departments we will need a second bit.

## A clock gives us arrows between the photographs

There are three different promises we might ask the staff to make.

| Promise | Question | Where to look |
| --- | --- | --- |
| Conservation | Can we account for everything that crossed the boundary? | The equation for a shift |
| Solvency | Did we have what we needed when we spent it? | Every prefix of the work |
| Settlement | Will the customer get what we owe now? | A future receipt from every starting point |

The first crew keeps the first two promises. These are **safety**
properties: if we drop a byte or spend a slot we don't have, there is a
finite piece of the history where we went wrong. Settlement is a
**liveness** property. After any finite number of waits the crew could
still start work and pay everyone.

Take the [custody contract](CUSTODY.md#consolidation-works-before-we-count-anything)
for a transparent first-in, first-out queue. A **cut** is a time at which
we take stock. A **flow** from one cut to another records the two words
that crossed the boundaries, with this equation in their original order:

```agda
before ++ received ≡ delivered ++ after
```

In [Settlement](src/Pacioli/Settlement.agda) a `Run` gives us the finite
word `held` at each natural number and a `tick` from each cut to the next.
A tick can be a single instruction, a whole shift, or a wait. It takes no
fixed amount of physical time. For any two cuts in order, `window` gives
us the flow over the intervening ticks.

This is a functor. Regard the clock as a category with one arrow from an
earlier cut to a later one, including an identity at each cut. A window
of length zero gives `idle`. The theorem `cut` says that splitting a window
anywhere and joining the flows with `then` gives the original flow. There
is no choice of accounting period hidden in the equation.

For a [buffer schedule](src/Pacioli/BufferTime.agda) we can also join the
actual operations first, keeping storage and cursors all along the way,
then read off what crossed the boundaries. `observe-path` proves we get
the same flow. The photographs give us the objects of this functor. We
lost the arrows.

## Freeze the debt and let the queue change

Pick a cut. Copy the *word* we owe at that cut onto a slip of paper.
Whenever we deliver, cross that many letters off the front of the slip.
Never add new arrivals to it. The queue itself can go on accepting work.

```agda
Settles r = ∀ i → EventuallyDelivers r i (held r i ⊑_)
```

Here `x ⊑ y` means that `y` starts with `x`. The proof gives us a later
cut, possibly the same cut if the slip was empty, and the rest of the
delivered word after the slip has been paid. The first two deliveries
of `ab` in our example discharge the opening `abab`. FIFO lets us
count occurrences in order even when the letters repeat. We make no claim
about the identity of a physical copy in memory.

Now ask for what sounds like a much weaker promise:

```agda
Responsive r = ∀ i → AtLeast 1 (held r i) → EventuallyDelivers r i (AtLeast 1)
```

Whenever we owe anything, eventually we will deliver **something**.
How can that be enough? Imagine a stack containing `a`. Every morning
we push a fresh `b` and every evening we pop it. The customer sees a
steady stream of `b`s. The `a` waits forever. Even separate counts of
the two letters balance. The FIFO equation would require `ab` to equal
`ba` on the very first day.

For a FIFO, suppose we have crossed off three of the four items on the
slip. If the window has delivered only three, the custody equation forces
the current queue to be nonempty. Apply responsiveness **at this new
cut**. Join the next receipt onto the earlier ones. Once we have four,
the same equation forces the first four to be the word on the slip.

This is the induction in `settlement`. Its measure is the number of
positions to cover on the original slip. Induction on the current queue
length would get nowhere with the second crew. The converse, `response`,
takes the first item of a nonempty slip. The two promises are equivalent.

Close the intake on a responsive run and we get a flush. `drain` proves
there is a finite window whose delivery is **exactly** the opening word
and whose closing queue is empty. `Schedule.flush` gives the same receipt
for a path of bounded buffer operations. Neither gives a deadline.

## One light per shift suffices

Put a light over the door. At the end of a shift turn it on if either
of these is true:

* We opened the shift owing nothing.
* We delivered at least one item during the shift.

The first clause lets an empty office close for good with a clean record.
The second lets a busy office keep its promises without ever closing.
A lit shift needn't have paid the whole slip.

[Signal](src/Pacioli/Signal.agda) proves `recurrence`:

```agda
Recurs r = ∀ i → ∃ λ j → i ≤′ j × light (tick r j) ≡ true

recurrence : ∀ r → Settles r ⇔ Recurs r
```

In temporal logic this is **always eventually** (`GF`): from every cut
we can find a lit shift, counting the one about to start. The light must
come on infinitely often. This is a Büchi condition on the sequence of
bits.

If we are in debt now, look ahead to such a shift. Either it delivers
something or its opening stock is empty, in which case we must already
have delivered something on the way there. That gives responsiveness.
Conversely, a window paying a nonempty slip contains a delivery. An empty
slip lights the very next shift by itself.

There is a reason this works equally well for the night watch and the
whole day. The following equation holds for any two consecutive flows:

```agda
light (f then g) ≡ light f ∨ light g
```

If the first shift is dark, it opened in debt and delivered nothing.
It **cannot** have left an empty office for the second shift. So the
second light now tells us exactly whether the whole day was lit.

There is a small categorical subtlety here. An idle shift in an empty
office lights up. An idle shift in debt stays dark. Give the target
category two objects, *empty* and *in debt*. Every arrow touching *empty*
has label 1. From *in debt* to itself we allow both 0 and 1. Compose by
OR. The identity labels are 1 and 0 respectively. `light-idle` and
`light-then` are the two functor laws. A one-object monoid with OR and
unit 0 would get one of the identities wrong.

We can't decide recurrence by watching an arbitrary run for a finite
time. But if we **know** that a shift returns to the same stock and the
program will repeat it forever, `cycle` gives a finite test. Inspect one
period. Our two-shift periods give 0 OR 0 for the first crew and 0 OR 1
for the second.

## Inside a pipeline the same question costs two bits

An upstream office opens with `a` and passes it to an empty downstream
office. The second office can hold it or pass it straight on.

| Downstream choice | Upstream light | Downstream light | Light seen from outside |
| --- | ---: | ---: | ---: |
| Hold | 1 | 1 | 0 |
| Pass on | 1 | 1 | 1 |

The first office delivered. The second opened empty. The firm opened
in debt. Did the firm deliver? No truth table on those two lights can
answer.

Delay the OR. Keep the pair `(opened empty, delivered something)` at
each office. The two composition laws fit on two lines:

```agda
shifts (e , a) (_ , b) = e , a ∨ b
stages (u , _) (d , b) = d ∧ u , b
```

Across time we keep the first opening and count a delivery in either
shift. Across offices the firm opened empty only if both offices did,
and only the downstream office can deliver to the customer. `bits-then`
and `bits-pipeline` prove these rules. We still need separate evidence
that the two offices agree on the handoff.

Could we find a cleverer report? Allow any encoding. Require the **same
reporting rule** at every office, since an office can sit on either side
of a junction. Give the consolidator just two reports and ask only for
the outside light. Even three possible report values are too few.

Here is the proof. Pick one letter `a` and prepare four shifts, all of
which receive it.

| Shift | Opening | Delivered | Closing | The two bits |
| --- | --- | --- | --- | --- |
| Hold | ∅ | ∅ | `a` | 10 |
| Pass | ∅ | `a` | ∅ | 11 |
| Fill | `a` | ∅ | `aa` | 00 |
| Replace | `a` | `a` | `a` | 01 |

Give me your report for one of these shifts, without telling me which.
I can recover both bits by using your consolidator twice.

1. Put my sender **before** your office. It opened owing `a` and sent
   it to you. The firm certainly opened in debt, so its light tells me
   whether you delivered.
2. Put an empty receiver **after** your office. I now know whether to
   make it accept `a` or nothing. It holds whatever it gets. This firm
   certainly delivered nothing, so its light tells me whether you opened
   empty.

`four-values` constructs a decoding that undoes the encoding of these
four cases into any proposed report type. That proves the lower bound.
It is the [continuation test](ACCOUNTS.md#one-more-withdrawal-suffices)
again, except that this time we tried putting a neighbour on **either side**.

## The lights need never coincide

We couldn't compute the outside light from the two local lights. Can
we tell from their histories whether the outside light recurs?

```agda
Recurs (Pipeline.both up down ack) ⇔ (Recurs up × Recurs down)
```

**Yes.** Here `ack` says that on every tick the exact word delivered
upstream is the word acknowledged downstream. `pipeline-recurrence`
follows by going back through settlement. The consolidated slip lists
the downstream debt first and the upstream debt second.

* If each office settles, wait for the upstream office to pay its slip.
  At that cut, everything on the original consolidated slip has either
  reached the customer or is in the downstream queue. Now ask the
  downstream office to pay the slip it has **at this later cut**.
* If the firm settles, the first part of its receipt pays the opening
  downstream debt. Everything after that part had to come through the
  internal handoff. Cancel the opening downstream word from the front
  to get a receipt for the opening upstream debt.

For example, start both offices with one `a`. On even shifts the first
office passes an `a` on and replaces it. The second holds both. On odd
shifts the first waits and the second delivers its oldest `a`.

```text
    shift         0 1 2 3 4 5 …
    upstream      1 0 1 0 1 0 …
    downstream    0 1 0 1 0 1 …
    outside       0 1 0 1 0 1 …
```

In temporal notation, the conjunction goes **between two promises**,
`GF up ∧ GF down`. Moving it inside, `GF (up ∧ down)`, would demand
repeated simultaneous service. These offices would fail that test on
every shift. They pay every slip.

## A zero-term can refuse a payment

Go back to the moving crew. It started with a full buffer. What gave it
room to append `ab`? The light has nothing to say about that. To see
the algebra of permission, start with cash.

Open the till with €50. Receive €70 and pay €70. Now try the two actions
in the opposite order, with no borrowing. Both orders post the very same
gross T-term `[70 // 70]`. Only the first can run.

Give a pair of natural numbers another job. Read `[a // b]` as an
instruction: **require b, leave a, carry any surplus through untouched**.
It is a partial translation. [Solvency](src/Pacioli/Solvency.agda) gives
its graph:

```agda
Runs (a // b) x y = ∃ λ k → x ≡ b + k × y ≡ a + k
```

Here we have already chosen which way to read the resource. The two
numbers are a *solvency profile*. They needn't be the gross amounts
posted. Write `▷` for “and then”. Only what the first action leaves can
fund the second action, so we clear the two middle amounts against each
other. `∸` is subtraction with a floor of zero.

```agda
(a // b) ▷ (c // d) = (c + (a ∸ d)) // (b + (d ∸ a))
```

The least possible stock at the join is the larger of `a` and `d`.
Every other way to join the actions adds the same surplus on both sides.
`join` and `split` prove that this multiplication is exactly relational
composition. `faithful` recovers the pair from its runs: take the least
opening and see what it leaves. Associativity follows by reassociating
the witnesses for the two intermediate balances.

```text
    receive 70, pay 70       [70 // 0] ▷ [0 // 70] = [ 0 //  0]
    pay 70, receive 70       [0 // 70] ▷ [70 // 0] = [70 // 70]
```

The first is the identity. The second is the identity **restricted to
tills holding at least 70**. Swapping a profile's sides undoes every run
that took place. The round trip remembers the entry condition. We can
even write a balance check as a payment followed by its reversal.

These are the familiar generators of the **bicyclic monoid**: receive
one, pay one. They cancel in that order. Every profile has a two-line
representative: pay `b`, then receive `a`. `Liquidity.realise` constructs
it. This is a different normal form from reducing a T-term by cancelling
equal amounts on both sides.

## One common run forces agreement in every group

Compare two tests of equality for profiles.

| Test | Meaning |
| --- | --- |
| Same profile | They admit exactly the same opening and closing pairs. |
| Same Pacioli group element | They share **at least one** opening and closing pair. |

The second line is `common-run`. For `[a // b]` and `[c // d]`, open
with `b + d`. The two closings are `a + d` and `c + b`. The condition
that these agree is precisely Ellerman's cross-sum test. Conversely, a
single common run gives both profiles the same change in stock.

Take **any** group-valued report of profiles that respects `▷` and its
identity. The group needn't be commutative. Suppose two profiles can
both take `x` to `y`. Put the money in first:

```text
    [x // 0] ▷ p = [y // 0]
    [x // 0] ▷ q = [y // 0]
```

These are equalities of profiles, valid even for an empty till. In a
group we can cancel the common deposit on the left. The reports of `p`
and `q` must agree. In the action monoid the same cancellation would be
unsound: the deposit might have hidden a difference in what we needed.

So posting is the **universal group image** of this action monoid.
`post-▷` proves the projection respects composition. `GroupReport.factor`
proves that any such report descends to a group homomorphism on the
Pacioli classes. Its values are forced since every class has a profile
as representative. Compare the [completion of amounts](FOUNDATIONS.md#a-completion-specifies-a-map-into-the-group):
there we choose how to enter an unsigned amount. Here we start with
actions that already have a direction and ask what making them invertible
will cost us.

## Requirements travel backwards

Suppose tomorrow's first payment will be 7. How much must I have at the
start of today's work? A profile that needs 4 and leaves 2 requires me
to bring another 5. I must start with 9.

```agda
need (a // b) n = b + (n ∸ a)

need-▷ : ∀ p q n → need (p ▷ q) n ≡ need p (need q n)
```

This is a small program logic. For any relation `R` on states, send a
precondition `P` forward to the states reachable from it, `sp R P`.
Pull a postcondition `Q` back to the states from which every `R` step
lands in `Q`, written `[ R ] Q`. `Action.adjunction` proves:

```agda
(sp R P ⊆ Q) ⇔ (P ⊆ [ R ] Q)
```

These are two readings of a Hoare triple. Both say that **every step
we take** from `P` establishes `Q`.
If the till refuses our withdrawal, there are no such steps. Even an
impossible postcondition passes that test. `reserve` therefore asks
separately for `Enabled`. For profiles the least opening that permits
the run and guarantees at least `n` afterwards is exactly `need p n`.

In the [`split` journal](src/Books/Trades.agda) the wallet pays €2,000
and €4,500 before it receives €5,200. Its euro profile is `[5200 // 6500]`.
Posting gives net spending of €1,300. `minimumOpening` gives €6,500.

`Liquidity.no-overdraft` runs the signed register forwards and proves
that meeting this threshold is equivalent to every balance being
nonnegative, including the opening one. Each transaction clears as a
unit. Whether to forbid borrowing in the first place is a policy choice.
If we want to repeat the calculation after tomorrow's trades, the profile
is [exactly the information we must retain](ACCOUNTS.md#one-more-withdrawal-suffices).

For the buffer, keep an account for **immediately writable space at the
end**. Appending spends it. Reading leaves it alone. Compaction credits
the length of the consumed prefix. Read the same path a second time for
custody and we get the opposite surprise: reading matters and compaction
disappears. `reconcile` says the two changes sum to the decrease in the
dead prefix, since all three stocks together make up capacity.

| Work, starting empty | Space profile | Initial room needed to append `EF` afterwards |
| --- | --- | ---: |
| Append `abcd`, read `ab` | `[0 // 4]` | 6 |
| Append `abcd`, read `ab`, compact | `[2 // 4]` | 4 |

`fits-after` proves an equivalence for a **legal path**. The opening
space meets the calculated requirement exactly when the next append
fits at the end of the path. This does not permit us to replay arbitrary
reads on a different buffer just because it has enough space.

Our second crew reads `ab`, compacts, then appends `ab`. The read earns
no space. The move earns two slots **before** the append spends them.
The space profile is `[2 // 0] ▷ [0 // 2] = [0 // 0]`. No opening room
required. The gross custody account is `[2 // 2]`. It still distinguishes
this shift from a wait, right up to the moment we take the group image.

There is a useful comparison with Nanofil's [M7 work on reusing access
checks](https://github.com/mbrock/filnix/blob/af72cfac0fc68d0dda4ba3b54257efc66783c592/nanofil/docs/m7.md).
A check establishes facts about a particular pointer and object. To use
it again, the validator needs those facts on **every** intervening path.
A call that might free the object can end their useful life. For our
one resource we can calculate just how much stronger the earlier check
must be to cover later spending along a given path.
A proof of room says nothing about the lifetime of a borrowed pointer.

## A short write tells us where to resume

In Nanofil's [Iris proof of the glibc write loop](https://github.com/mbrock/filnix/blob/af72cfac0fc68d0dda4ba3b54257efc66783c592/nanofil/rocq/glibc/libio/LibioWriteDq.v#L46-L107),
the loop head records how many of the original bytes remain, the pointer
advanced by exactly the difference, and a share of the original input.
The [call contract](https://github.com/mbrock/filnix/blob/af72cfac0fc68d0dda4ba3b54257efc66783c592/nanofil/rocq/glibc/libio/LibioWriteJoinDq.v#L52-L60)
allows a successful count of **zero**. We can re-establish the loop
invariant without getting any closer to the exit.

A run tells us what happened once. A theorem about a program has to say
which runs it covers. In [WriteLoop](src/Pacioli/WriteLoop.agda) we fix
the program and let the environment choose an arbitrary stream of budgets,
one for each call. This lets us ask exactly which environments let the
program finish.

The loop offers the remaining suffix again on every call. The sink
acknowledges the smaller of its budget and the amount left. After
completion we extend the history by idle steps. Here is `ShortWrites`:

| Calls made | Budget on last call | Accepted on last call | Sent so far | Still owed | Cursor |
| ---: | ---: | ---: | --- | --- | ---: |
| 0 | | | ∅ | `abcd` | 0 |
| 1 | 0 | 0 | ∅ | `abcd` | 0 |
| 2 | 2 | 2 | `ab` | `cd` | 2 |
| 3 | 0 | 0 | `ab` | `cd` | 2 |
| 4 | 8 | 2 | `abcd` | ∅ | 4 |

For **every** budget sequence and at **every** cut, `retained` gives us
the original storage, `cursor` gives the initial cursor plus the length
sent, and `checkpoint` gives the splitting equation:

```agda
unread source ≡ sent j ++ unread (state j)
```

This is enough to pick up at `cd` after the third call. It remains true
if the sink never takes another byte. For completion we can state the
exact additional assumption in two ways.

* Look at the run. Whenever something remains, there is a positive
  budget on this or a later call (`Fair`).
* Look only at the offers. Some finite prefix of the budgets adds up
  to at least the length of the original unread word.

`coverage` proves these equivalent. The first promise gives
responsiveness, hence settlement, hence a flush because there are no
new receipts. And `remaining` proves that the unpaid suffix at any cut
is what we get by dropping the sum of the budgets from the original
input. So a cut is empty exactly when its offers cover the input.

Conversely, once a prefix covers the input, the queue is empty and
stays empty. Every earlier nonempty cut must have had a positive offer
ahead of it. If we had only three places in total for `abcd`, the loop
could wait forever at `d` with its invariant intact.

The sink in the example offers ten places in total, accepts four bytes,
and can offer zero forever after that. Requiring infinitely many positive
offers would exclude this perfectly good execution. The **light** keeps
coming on because we have nothing left to pay.

Try `agda -I src/Pacioli.agda` and evaluate these lines one by one:

```agda
Signal.light _ (Settlement.tick Shifts.Moving.history 0)
Signal.light _ (Settlement.tick Shifts.Moving.history 1)
Signal.light _ (Settlement.tick Shifts.Stalled.history 1)
ShortWrites.Loop.sent 3
ShortWrites.Loop.finish ShortWrites.available
```

The first three answers are false, true, false. The fourth gives `ab`.
The last proof computes a cut, 4, and two equalities: everything was
sent and nothing remains.

Nanofil handles memory ownership and an error branch that we have left
out. Our theorem assumes exact acknowledgements on successful calls. It
cannot tell us how much a remote party took on a [failed handoff](CUSTODY.md#a-failed-handoff-leaves-two-witnesses),
or force an operating system to make progress. [The write that sent
nothing](RETRY.md#one-execution-runs-on-two-clocks) uses this loop as a
reference for a sink that remembers its position. With lost replies the
two parties can be reading the same history at different times.

Return to the photographs. To prove the first `a` will get through, we
can afford to forget every letter in the shift reports. To **resume**
the work we still need the unpaid letters. To **justify** forgetting
them in the first calculation we needed the equation for whole words.
Sometimes the richest books are the ones that let us issue the shortest
report.

Where do those four unpaid letters sit in the history of the moving
crew? [Inventory is a homotopy](HOMOTOPY.md) puts the customer and
supplier on a tree of words. They stay four letters apart forever.
We can prove that they reach the same end of the tree.
