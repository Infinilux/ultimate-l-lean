# Woodin's local ∞-Borel code quotient and actual collapse generics

Source: [Woodin's lecture notes, Theorems 1.59, 1.63 and 1.68](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=22).
The detailed proof of 1.63 in these notes establishes the projection
closure of HOD relative to a fine ultrafilter and fixed parameters.
Theorem 1.59 reduces ordinal-definable real sets of the corresponding
real-generated model to codes using this closure. Neither reflection
from §2.7/4.4 nor a Σ²₁ scale is used in the following prerequisites.

`gh_woodin_local_packet_quotient` constructs the set of traces on
a fixed internally countable σ of every ordinal-definable ordinal
packet, where the defining parameter p includes σ. This uses
separation on P(σ), so no a priori upper bound on the packet ordinals
is needed. It wellorders the quotient by the actual least relative-OD
ordinal labels and constructs the duplicate-free label set in HOD_p.
The quotient is countable in the native ambient AD model. It now uses
the exact relative-constructibility readout `GhPacketLaRead`, not the
ambient interpretation of the Boolean formula.

`gh_packet_la_read_exact` formalizes the actual L(P,x) truth via the
existing class-relativization compiler. `gh_relative_seed_exact_formula`
proves exact isomorphism of the common Jensen seed classes under a
full ordinal inner map. Consequently `gh_packet_la_read_absolute`
proves absolute readout of every literal packet under such maps,
even without assuming a particular packet came from the earlier
compressed diagrams. On legitimate packets this is exactly the
previously checked pure Boolean code read.

`gh_woodin_local_code_representatives` selects the least relative-OD
ordinal description of one packet for each trace label. It proves that
the actual table of ordinal-set-valued packets belongs to HOD_p.
`gh_woodin_local_filter_recovery` proves actual internal construction
of the exact real-induced membership set in *any* full ordinal inner
model containing the labels, table, and the real, as required by the
recovery half of Woodin 1.63 (2.3). This is not yet a proof that the
membership set is generic for a complete Boolean algebra.

`gh_woodin_local_hod_power_countable` gives an actual countable family
containing all native subsets of the ordinal label set in HOD_p.

`gh_woodin_relative_hod_collapse_generic` gives an actual generic for
Coll(ω,κ) over HOD_p for any native-countable ordinal κ. The poset
and its dense subsets are counted, not the entire proper-class inner
model. This closes the local generic-existence/non-vacuity requirement
in Woodin 1.63 (6.2) whenever the local alphabet κ is so bounded. It
also applies with a fixed real f combined into p, which provides a
generic over the larger relative-HOD class containing the relevant
ground and f.

The remaining source-exact steps are: (i) actual complete Boolean
algebra of ordinal-code traces (not only its exact countable quotient),
(ii) local real-induced genericity, (iii) the actual
countably complete ultraproduct, factorization and collapse truth
equivalence (5.1)--(5.4) of Woodin 1.63, and (iv) the symmetric
finite-support extension in 1.59. The relative-HOD and derived-model
representation conclusions have not yet been obtained; this is
an independent source-exact construction stage, not a scale.
