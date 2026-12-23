# The buffer as custodian

We ask a writer to write `EF`. It writes `ab` and returns zero. We ask
again. It writes nothing to the destination and returns two.

Both answers are right. The writer owed us `abcd` when we started.

A buffer makes it possible to receive something now and deliver it later.
In the interval, somebody has to remember **what is still owed, to whom,
and in what order**. Call this *custody*. A byte is easy to copy. What we
want to hand over exactly once is the responsibility for its delivery.

Zig's redesign of buffered I/O, known as *Writergate*, gives us a small
working institution in which to study that responsibility. We can inspect
both parties' books after a transfer. We can even arrange a transfer on
which they disagree.

## Two receipts for the same write

Give a Zig `Writer` four bytes of storage. Give its destination a rule:
on each call it accepts at most two bytes, oldest first. Here is a trace
from Zig 0.17.1. The destination column records everything it has received
since the start. The return value belongs to the application making the
current call.

| Call | New bytes accepted from caller | Still in custody | At destination |
| --- | ---: | --- | --- |
| `write("abcd")` | 4 | `abcd` | ∅ |
| `write("EF")` | 0 | `cd` | `ab` |
| `write("EF")` | 2 | `cdEF` | `ab` |
| `rebase(2, 2)` | | `EF` | `abcd` |
| `flush()` | | ∅ | `abcdEF` |

The first call fits. The writer copies the bytes into its own buffer and
issues a receipt for four. The second call doesn't fit. The destination
takes two bytes, both covered by the **previous** receipt. If the writer
returned two now, the application would think it could throw away `EF`.
Those two bytes would never arrive.

The third call fits in the space the second made. The fourth asks for two
free bytes while protecting the newest two. Only `cd` may go. The last
call settles the remainder with this destination.

Here is the same history as a journal. Give the source and destination
accounts for cumulative crossings of their respective boundaries. Give
the buffer an account for the stock in between. We choose to debit stock
on receipt.

| Event | Debit | Credit | Amount |
| --- | --- | --- | ---: |
| Accept `abcd` | In custody | From source | 4 |
| Deliver `ab` | To destination | In custody | 2 |
| Accept `EF` | In custody | From source | 2 |
| Deliver `cd` | To destination | In custody | 2 |
| Deliver `EF` | To destination | In custody | 2 |

Stop after the third row. From source stands at `[0 // 6]`, In custody
at `[6 // 2]` and To destination at `[2 // 0]`. The trial balance is
`[8 // 8]`. Read the outside accounts in their respective orientations
and we get **six received, two delivered, four outstanding**. The eight
on either side of the trial balance measures none of these on its own.

There is no need to claim that the buffer owns four bytes of wealth.
The stock measures the work left to do. The same four bytes that the
custodian can supply are the four it owes. Counting the memory borrowed
from an allocator would require another set of books: after the last row
the writer still has all four slots.

## Writergate puts the books where both parties can see them

Before Writergate, Zig programmers commonly wrapped a particular stream
in a separate buffering type. The type of the stream could follow it all
the way into a parser. With Writergate a parser can take a concrete
`*std.Io.Reader` and a formatter a `*std.Io.Writer`. Each interface holds
a slice of memory, local indices and a table of implementation-specific
functions, the *vtable*.

Putting the buffer **above the vtable** means that the common code can
inspect the books and act on them. A parser that finds the next integer
already in memory needn't ask what sort of device supplied it. A `write`
that fits copies into the free suffix, advances `end` and returns the full
count without calling the implementation. The implementation still gets
to decide how to make progress when the local resources don't suffice.

For instance, `Writer.drain` gets the buffered prefix and a vector of new
slices. The last slice can stand for a repeated pattern. A file writer
can offer old and new data together to the operating system. There need
never be a moment when all the bytes occupy the buffer. On a successful
file write of $n$ bytes with $b$ previously buffered, `Writer.consume`
does the following division:

$$
\begin{aligned}
\text{old bytes delivered} &= \min(n,b),\\
\text{old bytes retained} &= \max(0,b-n),\\
\text{new bytes to acknowledge} &= \max(0,n-b).
\end{aligned}
$$

If the file took five bytes against `abcd` and `EF`, the caller gets a
receipt for one and must offer `F` again. This arithmetic describes a
writer that passes the data straight through on a drain. Another writer
may accept new bytes into local storage. The general rule is to report
only how much of **this offer** it accepted.

Zig also lets a file reader offer a file directly to a writer through
`sendFile`. If the writer has no specialised transfer, the reader can
switch to ordinary reads. In our test against a fixed memory writer,
`stream` returned zero on the switch and `error.EndOfStream` on the next
call. The two-byte sink made progress by discharging a debt. Here the
reader made progress by changing its plan. A count of zero distinguishes
neither case from an idle step. A conservation proof alone cannot tell us
whether a loop retrying the operation will ever finish.

## The application changes sides

The file adapters give two remarkably short definitions of `logicalPos`.
Here they are side by side in the notation of the implementation:

```zig
// Io/File/Reader.zig
return r.pos - r.interface.bufferedLen();

// Io/File/Writer.zig
return w.pos + w.interface.end;
```

Fix an origin and follow a sequential file transfer without seeks.
`pos` tracks the file adapter's position. In positional I/O the adapter
can supply the offset explicitly, so we shouldn't identify it with a
shared operating system file cursor. Nor does a completed file write
establish that the data will survive a power failure.

| File position | Buffered | Application reading | Application writing |
| ---: | ---: | ---: | ---: |
| 100 | 20 | 80 | 120 |

For the reader, the file has supplied 100 and the application has taken
80. For the writer, the application has supplied 120 and the file has
taken 100. In both cases the custodian has received twenty more than it
has delivered. The application changes sides. That is enough to account
for the change of sign.

This is the point of keeping [the two readings of a T-account](FOUNDATIONS.md#a-completion-specifies-a-map-into-the-group)
available. We can agree on every crossing before choosing whose position
we want to report.

## The reader closes its books when it runs out of room

Read the file `abcdEF` with a four-byte buffer. Zig keeps the unread
sequence in `buffer[seek..end]`. The ordinary reader uses a contiguous
interval. There is no wraparound in this example.

| After | Dead prefix | Unread | Free suffix | File position | Logical position |
| --- | --- | --- | ---: | ---: | ---: |
| `take(2)` returns `ab` | `ab` | `cd` | 0 | 4 | 2 |
| `rebase(4)` | ∅ | `cd` | 2 | 4 | 2 |
| `peek(4)` returns `cdEF` | ∅ | `cdEF` | 0 | 6 | 2 |

`take` let the file run ahead. `rebase` moved `cd` to the front. `peek`
obtained the last two bytes without consuming any. A parser observing
only its position sees no change in either of the last two steps. The
file sees a read in one of them. A client holding a pointer into the old
storage has yet another concern: the same unread sequence can now live
at a different address. Zig's peek operations invalidate earlier peeks.

Write $s$ for `seek`, $e$ for `end` and $N$ for capacity. At every valid
state we have $0\le s\le e\le N$ and

$$
\underbrace{s}_{\text{dead}} +
\underbrace{(e-s)}_{\text{live}} +
\underbrace{(N-e)}_{\text{immediately writable}} = N.
$$

Before and after the move there are two unoccupied slots. Before it, we
cannot append a single byte without rearranging the contents. Afterwards
we can append two. This is a small liquidity problem. The question
“can I append now, without moving anything?” separates two states with
the same capacity, balance, unread sequence and absolute positions.

The default reader rebase performs exactly the [reduction](src/Pacioli/Reduction.agda)
of the local term `[e // s]` to `[e − s // 0]`, together with a memory
move that the group knows nothing about. To keep gross receipts and
deliveries, introduce a base $b$ counting the prefix already closed:

$$
(b,e,s)\longmapsto(b+s,e-s,0).
$$

The old and new registers agree even as **pairs**, before taking the
group quotient:

```text
[b // b] + [e // s] = [b + s // b + s] + [e − s // 0]
[0 // 0] + [4 // 2] = [2 // 2]         + [2 // 0]
```

This base is our way of reconstructing the history of the example. Zig's
generic reader has no such field. A ring can keep gross counters and wrap
its addressing instead. [The ring model](src/Pacioli/RingBuffer.agda)
proves bounds on counts; it makes no claim about preserving `cd`.

Now look back at the **writer's** `rebase(2, 2)`. It too made two slots
available and preserved a suffix. But it delivered `cd` to somebody else
to do so. Zig's default writer temporarily hides the protected suffix
from `drain`, then restores it behind whatever remains. The drain can
fail. We would be wrong to give every operation called `rebase` the
semantics of an internal closing entry.

## Consolidation works before we count anything

A custodian receives `abcdEF` and delivers `abdcEF`. All six deliveries
can be justified by quantity, even by a separate account for each letter.
Ask for the third letter and the error appears.

For a transparent, initially empty FIFO with no discards, let $R$ be the
word received, $D$ the word delivered and $B$ the word outstanding, oldest
first. Write juxtaposition for concatenation. The contract is

$$
R = D B.
$$

Receipt of a word $x$ appends it to both $R$ and $B$. Delivery of $x$
requires evidence that $B=xB'$; append $x$ to $D$ and retain $B'$. Both
steps preserve the equation by associativity. A direct transfer when the
queue is empty appends the same word on both sides. Compaction changes
none of the three words. A deliberate discard needs its own provision
in the contract if the recipient expects every byte.

Put two such custodians in series. Let $M$ be the word the first has
delivered and the second has acknowledged receiving. At a cut where the
two agree on that handoff, their books say

$$
R = M B_1, \qquad M = D B_2.
$$

Substitute once:

$$
\boxed{R = D B_2 B_1}.
$$

Suppose the destination has `ab`, the downstream buffer `cd` and the
upstream buffer `EF`. The firm as a whole owes `cdEF`. **The last
custodian in the pipeline comes first in the consolidated inventory.**
Reversing the factors would give `EFcd`. Consolidating three custodians
in either grouping gives the same order by associativity.

Only now take lengths. Length sends concatenation to addition and the
empty word to zero. We recover the familiar cancellation of an internal
account:

```text
[|R| // |M|] + [|M| // |D|] = [|R| // |D|] + [|M| // |M|]
                             ≈ [|R| // |D|]
```

The intermediate turnover is a zero-term. The sequence calculation used
substitution, with no inverses and no permission to commute the factors.
This is one route from ordered histories to commutative accounting. It
also tells us precisely what the simpler calculation forgot.

Even the consolidated word loses something. Move `cd` back upstream in
our description, leaving the downstream buffer empty. We still owe
`cdEF`. Can the downstream stage supply the next byte **without calling
its supplier**? The consolidated report cannot answer. This is the
[continuation test](ACCOUNTS.md#a-report-can-be-exact-and-still-be-a-bad-place-to-restart)
again, now applied to the boundary of a firm.

## A failed handoff leaves two witnesses

The hypothesis about $M$ deserves an experiment of its own. Use a fixed
reader containing `abcd` and a fixed writer with room for two bytes.
This is a complete Zig 0.17.1 test:

```zig
const std = @import("std");

test "inspect both parties after a failed handoff" {
    var storage: [2]u8 = undefined;
    var r: std.Io.Reader = .fixed("abcd");
    var w: std.Io.Writer = .fixed(&storage);
    try std.testing.expectError(error.WriteFailed, r.stream(&w, .unlimited));
    try std.testing.expectEqualStrings("ab", w.buffered());
    try std.testing.expectEqualStrings("abcd", r.buffered());
}
```

`Reader.stream` offers its buffered contents to `write` and advances
`seek` by the returned count on success. `Writer.fixedDrain` copies as
much as fits before returning `WriteFailed`. The reader gets no count.
The writer now contains `ab`. The reader still offers `abcd`.

Suppose we rescue the two bytes and then restart from the reader's
position. We get `ababcd`. Suppose instead we abandon the partial output
and start afresh. That works here because the destination is disposable
memory. It would take more evidence to justify the same decision about a
message already visible to another process.

We cannot eliminate the internal account by substitution yet. The first
party records an empty acknowledged prefix and the second can exhibit
`ab`. We need to reconcile the two records or explicitly abandon an
attempt. Counting both copies as outstanding deliveries quietly makes a
decision about responsibility that neither side authorised.

For a semantics of programs, compare two possible types of step, with
state $S$, error $E$ and result $A$:

$$
S \to E + (S \times A)
\qquad\text{and}\qquad
S \to S \times (E + A).
$$

The first gives the caller no new state on failure. It doesn't establish
rollback. The second lets us ask what state the failed attempt left.
When the other party is remote we may have to record *unknown* and ask
for a receipt later. Failure belongs in the history even when it supplies
no authority to book a completed transfer.

## Which effects disappear from a report?

Take concrete states as objects and legal sequences of steps as arrows.
The empty path is an identity; joining paths is composition. For the
transparent FIFO above, label each path by the pair of words crossing
its outside boundaries. Joining paths concatenates the two receipt words
and the two delivery words in time order. Taking lengths gives a pair of
natural numbers; taking the Pacioli class gives the net change in custody.
Each reading respects composition. Each can identify more paths.

An internal handoff in a pipeline and a reader compaction both have empty
outside labels. A direct transfer of `ab` has label `("ab", "ab")`.
All three become zero in the group. Only one delivered anything to the
customer. And only one of the first two moved responsibility between
custodians. A step can become an identity under one interpretation while
remaining consequential under another.

There are practical limits to this model. Zig's DEFLATE writer retains
history for matching and produces a different word from the one it
receives. Bytes in memory may already have contributed to the output.
A contract for the finished stream can ask whether decoding recovers
the input. A contract for restarting midway must also account for the
encoder's state. Neither follows from equating input and output lengths.

Even `flush` needs a named boundary. The default writer drains until
`end` is zero. A fixed writer leaves the result in its buffer. A
compressor distinguishes flushing a block from finishing the stream and
writing its footer. A file has a separate `sync` operation. Ask *which
obligation has been discharged?* before closing the account.

## What Agda checks at each boundary

[LinearBuffer](src/Pacioli/LinearBuffer.agda) keeps the initialised prefix
as a list and `seek` as a cursor. A `Path` must match the entire buffer
between steps. `put` needs room at the end; `get` needs enough unread
items. `compact` recovers exactly the dead prefix (`reclaimed`). After
compaction a previously impossible `put` can become legal.

`observe` forgets the layout. It gives each path a [Flow](src/Pacioli/Custody.agda)
from one unread word to another. With stock on hand at the start, the law
is `before ++ received ≡ delivered ++ after`. Compaction becomes the
identity. The theorem `observe-join` says we can split an execution at
any step, interpret the pieces independently and compose the answers.
Going backwards is unsafe: matching unread words alone would let us spend
the space we could recover without ever doing the compaction.

There are two ways to put the books together:

* In time, `then` matches closing stock to opening stock. Agda checks both
  identity laws and associativity. `post-then` preserves even gross amounts.
* Across stages, `pipeline` requires the exact word delivered upstream to
  agree with the word received downstream. `post-pipeline` preserves the
  group element. Gross amounts can differ by the internal turnover.

`interchange` connects the two. Imagine two stages and two shifts. If the
stages agree on the handoff **in each shift**, we can close each stage's
day and then consolidate, or consolidate each shift and then close the
day. We get the same flow, including the order of the outside words.
Agreement at day's end alone would not justify both calculations.

In `FourSlots`, the first stage takes `abcd`, passes `ab` on, compacts and
takes `EF`. The second passes only `a` out. Agda checks the outstanding
word `bcdEF`, the sum `[8 // 3]` and the outside account `[6 // 1]`.
The two accounts agree on five. Only the word tells us to deliver `b` next.

Will anyone ever get that `b`? Even if the parties agree on every
handoff, they can agree on zero bytes forever. [The books can balance
forever](TIME.md) asks what extra promise turns custody into settlement.

[The write that sent nothing](RETRY.md) finishes the failed handoff
using the fixed writer's own records. Put the two parties' books
together and we find a second queue: the bytes already delivered
for which the sender needs a receipt. How much can the sender work
out alone?

## Reading the implementation

The traces above come from Zig 0.17.1. The two-byte limit is a test
destination's policy. The failed handoff describes these fixed adapters,
not a promise that all failures leave a recoverable prefix. The Agda
proofs cover the sequential list model. They do not verify Zig's memory
moves, pointer lifetimes or operating system calls.

* Andrew Kelley, [Writergate](https://github.com/ziglang/zig/pull/24329),
  [the 0.15.1 release notes](https://ziglang.org/download/0.15.1/release-notes.html#Writergate)
  and [his account of the design](https://ziggit.dev/t/11330/4). The later
  [I/O as an Interface](https://ziglang.org/download/0.16.0/release-notes.html#IO-as-an-Interface)
  addresses how programs obtain I/O services.
* [Zig 0.17.1 source](https://ziglang.org/download/0.17.1/zig-0.17.1.tar.xz),
  under `lib/std/`: compare `Io/Reader.zig` (`stream`, `fill`, `defaultRebase`)
  with `Io/Writer.zig` (`write`, `consume`, `defaultRebase`, `fixedDrain`).
  Follow `logicalPos` in both `Io/File/Reader.zig` and `Io/File/Writer.zig`.
  For a writer with a different contract, compare `flush` and `finish`
  in `compress/flate/Compress.zig`.
