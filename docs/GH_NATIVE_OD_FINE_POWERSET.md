# Native OD fine measure on bounded powersets

The CK 3.5 premise is now actually constructed in the original native model
under the existing hard-case theta-zero input. No witness-reflection or
scale theorem is used.

* `gh_od_moschovakis` strengthens the already-formalized weak coding lemma:
  its program graph is **the least predecessor-closure**, defined by
  intersection over all closed sets, rather than an arbitrary recursively
  closed relation. The evaluator is OD and four tags are chosen in actual
  HOD and transferred as Baire reals. The least graph satisfies the original
  self-referential program equations in ZF.
* `gh_od_subset_surjection` uses that graph to construct an OD actual
  surjection from the whole real set onto the native P(γ), whenever an OD
  norm onto γ exists. It also handles the empty ordinal.
* `gh_od_fine_of_od_surjection` pushes the original OD fine countably
  complete Martin measure along the uniquely determined direct-image
  map S ↦ F[S]. This map and its pushforward are OD. A measure-one family
  consists of actual ω-enumerated sets, with the enumerations obtained by
  composing existing realizations; no object-level AC is added.
* `gh_bounded_generator_fine_measure` combines this construction with
  native N=L(P(γ)) from the original bounded absolute Boolean packet.
  It gives the generating P(γ), γ<Θ, and its actual OD fine countably
  complete measure simultaneously.

This supplies the two structural hypotheses of Caicedo–Ketchersid,
[*A trichotomy theorem in natural models of AD+*, Theorem 3.5](https://andrescaicedo.wordpress.com/wp-content/uploads/2009/12/adcf-final.pdf#page=19).
It does not assert CK's ordinal-definable ∞-Borel code theorem itself.
The latter only supplies an OD code, not its genuinely nonmaximal
constructibility degree or a positive tree. The exact fixed canonical
family outside U still needs an actual positive ordinary Suslin
tree, or another passing family with such a tree, in the same N.
