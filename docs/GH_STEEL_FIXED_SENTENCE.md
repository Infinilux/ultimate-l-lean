# Steel 6.8 and the fixed marked test

This is an alternative downstream reduction, not a new proof of Remark 4.4
or a tree for the canonical family. See [Steel, *The Derived Model Theorem*,
Corollary 6.8](https://math.berkeley.edu/~steel/papers/dm.pdf#page=37).

Steel's input is a **sentence** about HC, with a fixed predicate and a
candidate witness predicate. The original marked test has three real
parameters. The reduction `SteelMarked.fixedSentence_read` matches the
sentence to the literal `GhFixedGoal x f g E R` for every candidate E:

1. Take the fixed predicate to be the finite set A={x,f,g}. Its two Suslin
   trees exist in the same model (`finite_parameter_scs`); no OD assumption
   about the real parameters is needed.
2. Internally order these at most three reals lexicographically. Whether an
   element has a strictly smaller and a strictly larger element in A
   identifies it uniquely. A finite pattern in the sentence chooses the
   correct original x, f, and g in that order, even when they coincide.
3. The sentence recognizes omega and quantifies over actual functions from
   omega to omega in HC. E is the **second predicate**, never an element
   of HC. Thus the argument does not require the input or output oracle to
   be countable.
4. Apply Corollary 6.8 to that one sentence and read it back using the
   same A and parameter pattern. `fixed_of_steel68` gives
   `GhMarkedSCSBasis` conditional on the closed-sentence lowering theorem.

**Boundary.** Corollary 6.8 takes its input witness from the old derived
model. Knowing only that a witness exists in the original N, or only that
the new and old models have the same reals, does not supply that premise.
The theorem here does not prove reverse DMT, new-to-old transfer, equality
of Theta values, or the special positive tree. It introduces no assumption
that N is the old model.
