# Steel 6.4 Case 1: the stationary projection parameters

[Steel, The Derived Model Theorem, pp. 33–34](https://math.berkeley.edu/~steel/papers/dm.pdf#page=34) applies tree production to the first-witness definition with the two projected predicates as parameters. The stationary-tower comparison uses equality between the projection of the checked tree and the projection of its elementary image.

`gh_steel_ct_pair_projection_eq` proves this equality for both signs of a single actual pair. The premises are that the pair is complementary in the ground and that the actual Woodin-height countable stationary tower forces its coverage. An absolutely complementing pair at the scale used in the proof supplies that coverage; the endpoint takes the exact forcing certificate, not a new projection or branch assumption.

The check embedding and the collapsed elementary tower embedding are separate. The theorem constructs a literal function between their tree alphabets in the forcing extension, using the tower restriction table. The natural-coordinate identity gives the same projected real after applying this function to the label sequence. Consequently both ground signs push forward for every new real in the tower extension. The image signs are disjoint there by the synchronous tree rank, and the actual cover gives the reverse inclusions.

`gh_steel_ct_pair_parameter_read` identifies the collapsed image of the native projection as the exact positive predicate on *all* reals of the forcing extension. It also identifies the actual relative complement. This supplies the projection part of stationary-tower correctness for the Case 1 first-witness formula. It does not yet prove its remaining first-stage generic absoluteness or derive the SCS witness descent itself.

## First-witness read over the same tower

`hc_first_read_full_same_reals_ordinals` proves exact absoluteness for the first-stage formula when the two full models have the same reals and all ordinals. No least-stage ordinal or witness is supplied. The actual upper first stage has a lower ordinal preimage; fullness of the exact relative level puts the upper witness in the range. The firstness clause and defining matrix are then transported, in both directions. This is same-reals/same-ordinals transfer, not reflection of an arbitrary witness to SCS.

`gh_steel_ct_case1_stationary_read` applies this to the actual countable stationary presentation and to both absolutely complemented tree parameters. It constructs the relative seed, checks the two exact parameter identifications over all extension reals, and gives the same first-witness reading in the stationary target and the extension. The independent generic-absoluteness comparison between distinct small generic extensions, and the final SCS witness-descent argument, remain separate.
