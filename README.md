# pacioli

An Agda formalisation of David Ellerman’s mathematics of double-entry bookkeeping.
How can a debit to cash and a credit to revenue both record an increase?

Start with [The Pacioli group and the double-entry method](FOUNDATIONS.md) for
the distinction between reversing an account and choosing how to read it.
[Pacioli.agda](src/Pacioli.agda) re-exports the proof modules.

## Setup

Enter the development shell:

```sh
nix develop
```

Type-check the project:

```sh
agda src/Pacioli.agda
```
