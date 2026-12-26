import UltimateL_WoodinGHInfinitaryPure
import UltimateL_WoodinGHInfinitaryTree
import UltimateL_WoodinGHBooleanPacketBound
import UltimateL_WoodinGHThetaRegular
import UltimateL_WoodinGHTracedScaleSource

/-! An exact internally bounded ordinal code for the original payoff in the
same relative model. No scale on the local payoff is assumed. This is the
bounded-code input for an ordinal-generator/Vopěnka route, and does not
assert a Suslin tree in the smaller model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

/-- Unlike the earlier infinity-Borel interface, the literal packet is
bounded strictly below the native Θ. -/
def GhBoundedInfinityBorel (R θ A : M.Domain) : Prop :=
  ∃ τ P, M.mem τ θ ∧ M.IsOrdinal τ ∧ M.MemberSubset P τ ∧
    (∀ x, M.mem x R → ∀ T (s : Seed (M:=M) P x T), M.mem x A ↔ GhPureBooleanRead Z P x T s) ∧
    (∀ (L : Structure.{0}) (V : L.Models ZF) (a : FullMap L M), Im_d a.map →
      ∀ p x, a.map p = P → M.mem (a.map x) R → (M.mem (a.map x) A ↔ GhPureBooleanHit V p x))

private theorem bounded_pure_mode {w z S m δ X H L B q C D R A θ : M.Domain}
    (hw : M.IsOmega w) (hz : ∀ i, ¬ M.mem i z) (zw : M.mem z w) (fs : Fseq_space_d I w w S)
    (inf : M.IsInfiniteCardinal I w θ) (wt : M.mem w θ) (mt : M.mem m θ) (dt' : M.mem δ θ) (row : GhLocalBooleanRow (M:=M) δ S X H L B q)
    (ct : GhPrefixTable (M:=M) S C) (dt : GhPrefixTable (M:=M) S D)
    (read : ∀ x, M.mem x R → (M.mem x A ↔ GhModeEval Z w z S m δ X H L B q C D x)) :
    GhBoundedInfinityBorel Z R θ A := by
  have od := inf.1.1.mem dt'
  obtain ⟨τ,P,tt,ot,sub,packet⟩ := gh_boolean_packet_bounded Z hw zw inf wt mt dt' fs row ct dt
  have full_read (L₀ : Structure.{0}) (V : L₀.Models ZF) (a : FullMap L₀ M) (inr : Im_d a.map)
      (p y : L₀.Domain) (ep : a.map p = P) (xr : M.mem (a.map y) R) :
      M.mem (a.map y) A ↔ GhPureBooleanHit V p y := by
    obtain ⟨v,hv⟩ := ZF.exists_omega V
    have hv' := image_omega_kp_l a.map a.inj a.full V K hv
    have same : a.map v=w := hv'.eq_l Z.1 hw
    obtain ⟨o,ho,_⟩ := hv.1.1
    have zero : a.map o=z := Z.1.eq_of_empty_l (fun i hi => ((a.full o i).mp hi).elim fun b h => ho b h.1) hz
    obtain ⟨f,ff⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP V)) V hv v
    have ff' := image_fseq_l V Z a.map a.inj a.full hv hv' ff
    rw [same] at ff'
    have seq : a.map f=S := Z.1.eq_of_same_members _ _ fun t => (ff' t).trans (fs t).symm
    have dec := gh_pure_boolean_inner Z V a inr (P:=p) (x:=y) (m:=m) (q:=q) (C:=C) (D:=D)
      hv ho ff od (X:=X) (H:=H) (L:=L) (B:=B) (seq.symm ▸ row.graph)
      (by simpa only [same,zero,seq,ep] using packet)
    rw [same,zero,seq] at dec
    exact (read (a.map y) xr).trans dec.symm
  refine ⟨τ,P,tt,ot,sub,?_,full_read⟩
  intro x xr T s
  let L₀ := relativeModel Z T
  let V := la_model_zf_l T Z s.transitive
  let j := la_inner_l Z s.transitive
  let a : FullMap L₀ M := ⟨Subtype.val,j.inj,j.full⟩
  let p : L₀.Domain := ⟨P,s.contains_left Z⟩
  let y : L₀.Domain := ⟨x,s.contains_right Z⟩
  exact full_read L₀ V a j p y rfl xr

theorem gh_compressed_boolean_bounded_pure {w R S θ A : M.Domain} (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w θ) (wt : M.mem w θ) (fs : Fseq_space_d I w w S) (small : GhCompressedBoolean Z w R S θ A) :
    GhBoundedInfinityBorel Z R θ A := by
  obtain ⟨δ,X,H,L,B,q,_,dt,row,mode⟩ := small
  obtain ⟨z,hz,zw⟩ := hw.1.1
  rcases mode with direct|⟨C,D,ct,dd,cmp⟩
  · have empty : GhPrefixTable (M:=M) S z := fun p pz => (hz p pz).elim
    refine bounded_pure_mode Z hw hz zw fs inf wt (inf.1.1.transitive w wt z zw) dt row empty empty ?_
    intro x xr
    exact (direct x xr).trans ⟨fun h => .inl ⟨hz z,h⟩,fun h => h.elim And.right (fun k => (hz z k.1).elim)⟩
  · refine bounded_pure_mode Z hw hz zw fs inf wt wt dt row ct dd ?_
    intro x xr
    exact (cmp x xr).trans ⟨fun h => .inr ⟨zw,h⟩,fun h => h.elim (fun k => (k.1 zw).elim) And.right⟩

theorem gh_bounded_infinity_borel_of_diagram {w R S θ A : N.Domain}
    (inner : Im_d e.map) (nr : Baire_d J w R) (th : Theta J R θ)
    (inf : N.IsInfiniteCardinal J w θ) (wt : N.mem w θ)
    (fs : Fseq_space_d J w w S) (real : Baire_d I (e.map w) (e.map R)) (ad : AD_d I)
    (ar : N.MemberSubset A R) {κ T E C F root : M.Domain}
    (ord : M.IsOrdinal κ) (sub : M.MemberSubset T κ) (wf : Wf_rel_d T E) (rt : M.mem root T)
    (labels : ∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s (e.map S))
    (den : ∀ x, M.mem x (e.map R) → ∀ V, Bsem_d I T E C F x V → (M.mem x (e.map A) ↔ M.mem root V)) :
    GhBoundedInfinityBorel W R θ A :=
  gh_compressed_boolean_bounded_pure W nr.1 inf wt fs
    (gh_infinitary_compression Z W e inner nr th fs real ad ar ord sub wf rt labels den)

theorem gh_bounded_infinity_borel_of_suslin {w R A θ : N.Domain}
    (inner : Im_d e.map) (nr : Baire_d J w R) (th : Theta J R θ) (inf : N.IsInfiniteCardinal J w θ) (wt : N.mem w θ)
    (real : Baire_d I (e.map w) (e.map R))
    (ad : AD_d I) (ar : N.MemberSubset A R) {α Q F T : M.Domain}
    (op : M.IsOrdinal α) (prod : M.IsCartesianProduct I Q (e.map w) α)
    (fs : Fseq_space_d I (e.map w) Q F) (tree : Tree_d (M:=M) F T)
    (proj : ∀ x, Tp_projection_d I (e.map w) (e.map w) Q F T x ↔ M.mem x (e.map A)) :
    GhBoundedInfinityBorel W R θ A := by
  obtain ⟨S,words⟩ := ZF.fseq_space_exists_l J W nr.1 w
  have words' := image_fseq_l W Z e.map e.inj e.full nr.1 real.1 words
  obtain ⟨ν,X,H,L,Y,i,on',g,ix,read⟩ := gh_projection_boolean_diagram Z real words' op prod fs tree
  refine gh_bounded_infinity_borel_of_diagram Z W e inner nr th inf wt words real ad ar on' g.nodes g.wf ix ?_
    (fun x xr V ev => (proj x).symm.trans (read x xr V ev))
  rintro a s _ ⟨p,pr,pb⟩
  obtain ⟨_,_,_,ss,pr'⟩ := g.labels p pb
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
  exact ss


#print axioms gh_compressed_boolean_bounded_pure
#print axioms gh_bounded_infinity_borel_of_diagram
#print axioms gh_bounded_infinity_borel_of_suslin
/-- Actual bounded codes throughout the original UB-generated trace model.
This keeps the literal Θ of that model, rather than a bound in the larger
common AD model. -/
theorem gh_traced_bounded_infinity_borel_checked :
    GhTraced fun {L} Z R => ∀ θ, Theta (kp_pair_l (ZF.modelsKP Z)) R θ →
      ∀ B, L.MemberSubset B R → GhBoundedInfinityBorel Z R θ B := by
  intro V C count pc tr w R A S real sub ub small D θ th B br
  obtain ⟨u,U,Γ,rr,top,trace⟩ := (satisfies_trace D).mp tr
  have eqw : u = w := rr.1.eq_l C.1 real.1
  subst u
  have eqR : U = R := baire_unique_l (pairs C) C.1 rr real
  subst U
  obtain ⟨p,T,pair,tc,_⟩ := show Trace (M:=V) R Γ from trace
  let big : Seed (M:=V) Γ R T := ⟨p,fun x => (pair x).trans or_comm,tc⟩
  let L := relativeModel D S
  let Z := la_model_zf_l S D small.transitive
  let j := kp_pair_l (ZF.modelsKP Z)
  let R' := small.real D
  let WD := la_model_zf_l T D big.transitive
  obtain ⟨m,inner,_,ad,v,nr,hi,sus⟩ := gh_trace_pointwise_cover C count pc real top trace sub ub small big
  let a : L.Domain := ⟨A,small.contains_left D⟩
  obtain ⟨s,hs⟩ := seed_exists Z a R'
  have all : ∀ y : L.Domain, La_d s y := by
    have eq : s.val = S := (hs.image D Z (la_inner_l D small.transitive)).unique D small
    have same : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : L.Domain) := Subtype.ext eq
    rw [same]
    exact la_model_all_l D small.transitive
  have ar : L.MemberSubset a R' := fun x hx => sub x.val hx
  have reg := gh_theta_regular Z nr ar hs all th
  obtain ⟨i,it⟩ := th.2.1.1
  obtain ⟨κ,_,_,vk,kt,_,_,_⟩ := gh_reflecting_ranks Z nr th it R'
  have vt := th.1.transitive κ kt v vk
  let inf : L.IsInfiniteCardinal j v θ := ⟨reg.1,ZF.exists_inclusionInjection Z j (th.1.transitive.memberSubset vt)⟩
  have bUB := (sus B br).1
  let ji := la_inner_l D small.transitive
  have bsub : V.MemberSubset B.val R :=
    (image_subset_iff_l Subtype.val ji.inj ji.full).mpr br
  obtain ⟨α,Q,F,H,ord,prod,word,tree,proj⟩ := (sus B br).2
    (gh_ub_scale C count pc real bsub bUB)
  exact gh_bounded_infinity_borel_of_suslin WD Z m inner nr th inf vt hi ad br ord prod word tree proj

#print axioms gh_traced_bounded_infinity_borel_checked
end UltimateL.Intro.RankMarker
