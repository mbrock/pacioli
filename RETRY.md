# The write that sent nothing

We have four bytes to send. The receiver takes two and tells us so.
It takes the other two and the reply goes missing. On the third call
it takes **nothing**. This time we get a reply.

| Call | We offer | Receiver adds | Reply | Receiver has | We must keep |
| ---: | --- | --- | --- | --- | --- |
| 1 | `abcd` | `ab` | Through 2 | `ab` | `cd` |
| 2 | `cd` | `cd` | Lost | `abcd` | `cd` |
| 3 | `cd` | ∅ | Through 4 | `abcd` | ∅ |

Which call finished the write?

The customer got the goods on the second call. We got the use of
the last two slots back on the third. We can now compact the buffer
and put something else there. A reply saying “I took zero **this
time**” would have been useless. The reply said “I have four **in
all**.”

There are two questions here. How did the receiver know to skip both
bytes on the third call? And how do we know we really had to keep
them until then? We can answer the second question even if we give
the sender a perfect memory.

## Three histories fit the sender's books

Cover the two columns about the receiver. Stop just after call 2.
We have a receipt for `ab`, a record of offering `cd` and no answer.
Suppose the receiver can take any initial part of an offer, including
none of it, and we can't see how much room it has.

| What the receiver has | What needs a receipt | What still needs delivery |
| --- | --- | --- |
| `ab` | ∅ | `cd` |
| `abc` | `c` | `d` |
| `abcd` | `cd` | ∅ |

All three give us the same local history down to the contents of
the buffer, the cursor and every reply we've seen. If we throw away
`c`, the customer in the first row might never get it. If we append
`cd` blindly, the customer in the last row gets it twice. Taking
better notes on our side wouldn't help.

Try `agda -I src/Pacioli.agda`:

```agda
ThreeHistories.alternatives
```

Agda gives us `"ab"`, `"abc"`, `"abcd"`. We asked the proof for a
history with no bytes, one byte or two bytes awaiting confirmation.
It **constructs a schedule** for the receiver in each case. We ran
the three schedules to get the answers.

This is a different use of the [partition of histories](DISTINCTIONS.md).
Usually we ask what a report forgot. Here we give one party its entire
journal and ask what the other party might have done.

## A Zig writer can supply the missing evidence

In [the failed handoff](CUSTODY.md#a-failed-handoff-leaves-two-witnesses),
Zig's fixed writer copies `ab` and returns `WriteFailed`. The reader
gets no count and still offers `abcd`. We can finish that particular
job because both parties are in the room.

Give the writer a byte of old business, `>`, so that mistaking its
closing position for the amount of the transfer will cost us a letter.
This is a complete test for Zig 0.17.1:

```zig
const std = @import("std");

test "recover the prefix left by a failed stream" {
    var out: [5]u8 = undefined;
    var r: std.Io.Reader = .fixed("abcd");
    var head: std.Io.Writer = .fixed(out[0..3]);
    try head.writeAll(">");
    const before = head.end;

    try std.testing.expectError(error.WriteFailed, r.stream(&head, .unlimited));
    try std.testing.expectEqualStrings(">ab", head.buffered());
    try std.testing.expectEqualStrings("abcd", r.buffered());

    r.toss(head.end - before);
    try std.testing.expectEqualStrings("cd", r.buffered());
    var tail: std.Io.Writer = .fixed(out[head.end..]);
    try std.testing.expectEqual(2, try r.stream(&tail, .unlimited));
    try std.testing.expectEqualStrings("", r.buffered());
    try std.testing.expectEqualStrings(">abcd", &out);
}
```

Save it as `retry.zig` and run `zig test retry.zig`. The writer went
from position 1 to position 3, so we can retire two bytes from the
reader. `toss` doesn't copy anything. It records a transfer that
already took place.

Why believe the subtraction? In the [Zig source](https://ziglang.org/download/0.17.1/zig-0.17.1.tar.xz),
`lib/std/Io/Writer.zig`'s `fixedDrain` advances `end` by the length
it copies before returning the error. In `lib/std/Io/Reader.zig`,
`stream` advances `seek` only after `write` returns a count. Nobody
else writes to `head`. Its bytes stay put and we preserve them as
the beginning of the result.

A writer that drains to a socket and reuses its buffer can leave a
*smaller* `end` after delivering data. The test gives us no rule for
recovering from an arbitrary Zig error. It shows what we bought by
having a second witness with a known contract.

## One buffer holds two queues

Put the receiver out of sight again. We'll call it the **sink** and
ask it to keep one extra figure: its position in the stream. The
sender keeps the last position it heard about. For now imagine both
numbers grow without bound.

The sender offers everything it keeps, together with its last confirmed
position. The sink subtracts that position from its own and skips that
many bytes. It can then take a prefix of what's new. It commits those
bytes and advances its position together. A reply reports the resulting
position. If the reply gets lost, the sink keeps its progress and the
sender changes nothing.

These are sequential calls to one sink. A reply is fresh for this call
or lost for good. We assume stable contents for the retained bytes and
no other writer to this stream. The atomic step at the sink is part of
the contract. A crash between changing the data and recording the
position would give us a different problem.

Stand where we can see both parties. Write `P` for the word already
delivered but **pending** confirmation, `O` for the word still **owed**
to the sink. Throughout the run,

```text
retained = P ++ O
```

`++` puts one word after another. The oldest bytes need a receipt.
The newer ones need delivery. The sender knows the whole word but can
lose sight of the cut between them.

Now watch a shift of arbitrary length. We can load fresh input `I`,
commit bytes `D` at the sink, retire bytes `R` at the sender and
compact the buffer. A prime marks closing stock. Here are the two
books we can check directly:

```text
sink:                 O ++ I = D ++ O′
sender:          P ++ O ++ I = R ++ P′ ++ O′
```

Substitute the first line into the second. Both sides now end in
`O′`. Cross it out:

```text
confirmations:        P ++ D = R ++ P′
```

**The bytes awaiting confirmation form a FIFO queue.** The first
delivered are the first released. We didn't have to stipulate this
law. It follows by cancellation from delivery in order and the actual
movements of the sender's cursor. Even if the reply contains just a
number, we know exactly *which word* it retired.

In [Custody](src/Pacioli/Custody.agda), `pipeline` puts two stages
together. `residual` goes backwards: given the first stage and the
whole, with the indicated splits and common intake, it recovers the
second stage. `pipeline-residual` and `residual-pipeline` check both
round trips. We can do this before counting, without putting inverses
into the alphabet or sorting a single letter.

[Handoff](src/Pacioli/Handoff.agda) applies this to one physical
buffer. `Shift.path` is a legal [buffer path](src/Pacioli/LinearBuffer.agda),
so even a temporary demand for space has to fit. `arrived` counts a
byte in the sink's word only when the sink accepts it as new.
`receipts-join` lets us recover the missing queue shift by shift or
from the day's books. We get the same answer.

Here are the entries for the last two calls of our example. We write
`[in // out]` for each account's two columns.

| Call | Owed to sink | Pending confirmation | Retained at sender |
| ---: | ---: | ---: | ---: |
| 2 | `[0 // 2]` | `[2 // 0]` | `[0 // 0]` |
| 3 | `[0 // 0]` | `[0 // 2]` | `[0 // 2]` |

Call 2 is an internal transfer. On combining the first two accounts
we get `[2 // 2]`, equivalent to zero. The sender's cursor really did
stand still. Yet the customer's entire remaining claim is gone.
Call 3 clears the other account. This is why the third call can give
us space without delivering anything.

Measure the space after compaction on both sides of a fresh receipt.
`pinned` says the difference is exactly the length of `P`. Until we
get the receipt, even the best packing of this linear buffer leaves
those slots occupied. Moving a cursor and recovering contiguous space
are still [different operations](TIME.md#requirements-travel-backwards).

## Four slots force a five-position dial

If we can retain at most four bytes, the sink can be ahead of our
last confirmed position by 0, 1, 2, 3 or 4. We only need to distinguish
those five cases. Keep both positions modulo 5 and measure the forward
distance round the dial. Modulo 4 would confuse “took nothing” with
“took everything” on a full offer.

Try it across a wrap. In `LostReply`, we load `abcd`, lose the reply
for `ab`, then obtain a fresh receipt. We compact `cd` and load `EF`.

| After | Sender's dial | Sink's dial | Retained | Pending | Owed |
| --- | ---: | ---: | --- | --- | --- |
| Opening | 0 | 0 | `abcd` | ∅ | `abcd` |
| Commit `ab` | 0 | 2 | `abcd` | `ab` | `cd` |
| Confirm, compact, refill | 2 | 2 | `cdEF` | ∅ | `cdEF` |
| Commit `cdE`, lose reply | 2 | 0 | `cdEF` | `cdE` | `F` |
| Retry `cdEF`, lose reply | 2 | 1 | `cdEF` | `cdEF` | ∅ |
| Confirm | 1 | 1 | ∅ | ∅ | ∅ |

On the retry the sink goes from the sender's 2 through 3, 4, 0 to
find an overlap of three. It takes just `F`. Run these at the same
Agda prompt:

```agda
Handoff.accept _ _ LostReply.wrapped 8
Handoff.arrived LostReply.retries
Handoff.owed LostReply.paid
Handoff.pending LostReply.paid
```

The answers are `F`, `abcdEF`, the empty list and `cdEF`. We have
delivered all six bytes exactly once. `LostReply.blocked` proves that
even after compaction we cannot fit a single `G` until we get a receipt.

Could a cleverer receipt do better? Let the buffer hold at most $N$
bytes. Let the sink report **any function of its cumulative position**.
Give the recovery program the entire offer, the *unbounded* old
position and the fresh report. Let it manufacture any word it likes,
as long as appending that word to the prefix the sink took gives
exactly the offer.

Offer $N$ copies of `a`. If two cuts in this one offer give the same
report, the recovery program gets identical arguments. It must supply
the same ending both times. Cancel that ending. The two initial pieces
must have been equal, so they had the same length. Thus **every window
of $N+1$ consecutive positions must carry different marks**.

Suppose there are just enough marks. Slide the window one place:

```text
positions   0  1  2  3  4  5  6
marks       B  E  A  D  C  ?
               E  A  D  C  B  ?
                  A  D  C  B  E
```

The new mark must be the one that just left. All the others are still
in the window. So we have derived the dial, up to renaming its digits,
without even requiring the sink to have an operation called “advance”.
In [Odometer](src/Pacioli/Odometer.agda), `exact` gives the recovery
algorithm, `minimum` the lower bound, `Tight.period` the forced repeat
and `Tight.relabel` the renaming. The lower bound needs an alphabet
with at least one letter.

Freshness does real work here. Even with **one slot**, suppose we're
at position 7 and must accept a receipt for 8 but reject any receipt
for positions 0 through 7. A two-position dial labels 6 and 8 alike.
More generally, if positions $i<j$ share a mark, stop at $j-1$ and
present it. The fresh and stale cases demand opposite answers.
`Stale.unbounded` proves the marks must then distinguish every position.
This concerns a position mark used alone with the old offset. A bound
on message lifetime or a separate way to match replies to calls would
change the evidence available to the program.

## One execution runs on two clocks

Return to the four bytes and stop loading new input. On each call let
the sink have a budget for **new** bytes, after it skips any overlap.
Choose the budgets and which replies get through however you please.
Compare this execution with [the ordinary short-write loop](TIME.md#a-short-write-tells-us-where-to-resume)
on exactly those budgets, with perfect replies.

Let $W(j)$ be the word the ordinary loop has sent after $j$ calls.
Let $h(j)$ be the number of calls through the most recent reply we've
heard by then, or zero if we've heard none. [Retry](src/Pacioli/Retry.agda)
proves these equalities at **every cut**:

| What we read | Word | Proof |
| --- | --- | --- |
| What the sink actually got | $W(j)$ | `Sink.matches` |
| What the sender released | $W(h(j))$ | `Sender.matches` |

`lag` identifies the word between the two readings:

```agda
Sink.sent j ≡ Sender.sent j ++ pending (state j)
```

For fixed budgets the sink's progress is independent of which replies
arrived. The sender reads the very same history on a clock that stops
when a reply goes missing and catches up in one jump. This says nothing
about elapsed time or the cost of sending the same bytes again.

The proof runs the retry loop. Each call drops its budget from the
word still owed, stopping at the end. A reply leaves that word alone
and makes it the sender's new retained word. Without a reply the
sender keeps its previous one. That proves the two *remainders*.
Both the owed word and the retained word began as the original input.
Neither received any more bytes. Cancel the corresponding remainders
to get equality of the words delivered, including their order.

Now we can state two exact progress conditions. `Sink.coverage` says
the sink settles precisely when some finite stretch of budgets from
the start covers the input. `Sender.coverage` says the same thing with
the sum taken **through the last reply**. For nonempty input we need
a reply on or after the call that completes delivery. A generous sink
and an earlier successful reply don't suffice.

`FinalReply.Lost` gives the sink budgets 2, 2 and then zero forever.
Only the first reply gets through. `arrived-once` proves settlement at
the sink. `stuck` proves the sender never settles. `FinalReply.Found`
changes one bit: the reply on the third call gets through.

```agda
FinalReply.Found.Sink.sent 2
FinalReply.Found.Sender.sent 2
FinalReply.Found.Sink.sent 3
FinalReply.Found.Sender.sent 3
```

Read down the answers: `abcd`, `ab`, `abcd`, `abcd`.

## A busy stream pays for its own receipts

What if we keep refilling? The two clocks above describe a single
flush. With fresh input, missing replies can hold up the next load.
But the capacity limit now gives us an unexpected way to audit the
sender, even without inspecting a single reply.

Return to the queue we recovered by cancellation:

```text
P ++ D = R ++ P′
```

Have we retired **all** the bytes that were pending at the start of
the shift? `R` has to begin with `P`. Both words are initial pieces
of the same word, so we need only compare their lengths. Move the
terms across the equality. The test becomes:

```text
length P′ ≤ length D
```

If the closing backlog fits inside the new business, every old item
has gone. This is [Settlement.turnover](src/Pacioli/Settlement.agda),
applied to confirmations by `Shift.witnessed`. The argument needs
FIFO. A clerk who always pays the newest claim first could pass the
length test while leaving the oldest claim untouched.

The closing backlog fits in $N$ slots. So if the sink receives $N$
**new** bytes, all the old pending items have been confirmed. We
also know it has received everything that was still owed to it at
the opening. Those latter bytes might now be waiting for receipts
themselves. Give the sink another $N$ new bytes and those receipts
must have come through too.

`Schedule.busy` proves that if we can always look ahead and find a
capacity's worth of new deliveries, the sender settles every opening
debt. It uses [settlement across a pipeline](TIME.md#the-lights-need-never-coincide).
We didn't have to assume a separate promise about replies. A finite
buffer couldn't sustain that traffic without them. Counting *attempts*
instead would miss the point: we could offer `cd` forever.

The dangerous moment is the end of the job. Once the sink has
everything, there may never be any new business to force a receipt.

## The cursor records what we can certify

We still owe an answer to the question about perfect memory. Perhaps
after a long sequence of successes and losses a sender could deduce
more than the last position it heard about.

Go back to a single flush. [Knowledge](src/Pacioli/Knowledge.agda)
fixes the input, opening tag and pattern of replies. Let the sink's
private budgets vary. Two runs look alike through a cut if the sender
has exactly the same buffer and confirmed tag **at every cut so far**
(`SameThrough`). That includes the contents it offered and the receipt
on every successful call. `PossibleGap` exhibits another run that looks
the same and has a specified word awaiting confirmation.

* After a fresh reply the only possible gap is empty (`heard`).
* After a lost reply **every prefix of what we retain** is a possible
  gap, and there are no others (`missed`).

Suppose the last call was silent. Keep the original execution through
the last reply, or start at the beginning if we never heard one.
Give the sink zero budget on every subsequent call up to the last.
On that last call, let it take the prefix we want. The sender's
history hasn't changed anywhere. In particular we can choose the
empty prefix. Whatever the actual sink has done, there is always a
compatible run in which it got *only* what we have released (`least`).

Call a word certain if it begins the sink's output in **every** run
that looks the same to the sender. The theorem `certain` says:

```agda
Certain j w ⇔ (w ⊑ Actual.Sender.sent j)
```

In the [tree of words](HOMOTOPY.md), put a pin at every place the
receiver might have reached. The sender's cursor marks the end of
their longest common prefix. What looks in the code like an integer
used for array indexing is also the exact boundary of the sender's
knowledge about delivery.

This gives us a test for an account system. Name an action, such as
discarding the only replay copy of `c`. Ask which fact would justify
it. Then ask whether everyone who has to take that action can tell
the histories apart in which the fact is true and false. In our
example the joint books could justify the action on call 2. The
party holding the memory couldn't. The useful work of call 3 was to
bring that fact home.
