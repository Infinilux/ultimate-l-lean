import UltimateL_WoodinGHWoodinTupleOrder

/-! Every genuinely nonempty old unary code on the canonical arity-n
stratum gives an actual condition in P∞, and acceptance by an arbitrary
longer word is exactly the intended prefix cylinder. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive BooleanZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1800000

theorem gh_woodin_tuple_condition {w S p P n c R : M.Domain} (real : Baire_d J w R)
    (word : Fseq_space_d J w w S) (carrier : GhWoodinTupleCarrier Z w S p P)
    (nw : M.mem n w) (hc : Hb_d p c) (valid : GhWideCode Z w S c)
    (live : ∃ s x, Fn0_d n R s ∧ Rs_pack_d J w s x ∧ GhWideCodeRead Z w S c x) :
    ∃ a, M.mem a P ∧ ∀ t, GhWoodinTupleAt Z w S p a t ↔
      ∃ s x, Fn0_d n R s ∧ M.MemberSubset s t ∧ Rs_pack_d J w s x ∧ GhWideCodeRead Z w S c x := by
  obtain ⟨A,B,O,z,L,C,st,fib,_,_,_⟩ := gh_woodin_tuple_fibre Z real word p nw
  obtain ⟨q,qb,good⟩ := gh_wide_class_of_valid_code Z fib.1 fib.2.1 hc valid
  have lives {u x : M.Domain} (fu : Fn0_d n R u) (pk : Rs_pack_d J w u x) : M.mem x A :=
    (st x).mpr ⟨R,u,real,(real.2 x).mpr (fn0_function_l K pk.1.1),fu,pk⟩
  have nz : ¬ M.SameMembers q z.val := by
    intro equal
    obtain rfl := Z.1.eq_of_same_members _ _ equal
    obtain ⟨s,x,sf,pack,yes⟩ := live
    exact fib.2.2.2.2.1 x (lives sf pack) ((good x (lives sf pack)).mpr yes)
  obtain ⟨a,ap⟩ := J.total n q
  refine ⟨a,(carrier a).mpr ⟨n,nw,q,ap,A,B.val,O.val,z.val,L.val,C.val,st,fib,qb,nz⟩,fun t => ⟨?_,?_⟩⟩
  · rintro ⟨m,_,r,ar,A',B',O',z',L',C',st',fib',_,_,s,x,R',real',fn,sub,xa,pack,hit⟩
    obtain ⟨rfl,rfl⟩ := J.injective ap ar
    obtain rfl : A'=A := Z.1.eq_of_same_members _ _ fun y => (st' y).trans (st y).symm
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_wide_fibre_unique Z fib fib'
    obtain rfl : R'=R := Z.1.eq_of_same_members _ _ fun x => (real'.2 x).trans (real.2 x).symm
    exact ⟨s,x,fn,sub,pack,(good x xa).mp hit⟩
  · rintro ⟨s,x,fn,sub,pack,yes⟩
    have xa := lives fn pack
    exact ⟨n,nw,q,ap,A,B.val,O.val,z.val,L.val,C.val,st,fib,qb,nz,s,x,R,real,fn,sub,xa,pack,(good x xa).mpr yes⟩

#print axioms gh_woodin_tuple_condition
end UltimateL.Intro.RankMarker
