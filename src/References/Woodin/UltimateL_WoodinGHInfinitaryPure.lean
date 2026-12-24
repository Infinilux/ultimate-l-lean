import UltimateL_WoodinGHInfinitaryPayload

/-! A single two-place formula for the compressed code. In the direct
case the mode is zero. In the comparison case it is omega. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

set_predicate GhModeEval / ghModeEval_m (w z S m δ X H L B q C D x) in M using Z, Z.1, I :=
  ⟪(z ∉ m ∧ GhBooleanRowHit(X,H,L,B,q,x,w)) ∨ (z ∈ m ∧ GhPrefixLess(w,δ,S,X,H,L,B,q,C,D,x))⟫

set_option maxHeartbeats 2500000 in
set_predicate GhPureBooleanHit / ghPureBooleanHit_m (P x) in M using Z, Z.1, I :=
  ⟪∃ w z S m δ X H L B q C D, Formula.satisfies_isOmega_iff(w) ∧
    (∀ i, i ∉ z) ∧ fseq_space_sat_l(w,w,S) ∧ GhUnpackBoolean(w,z,S,P,m,δ,X,H,L,B,q,C,D) ∧
    GhModeEval(w,z,S,m,δ,X,H,L,B,q,C,D,x)⟫

def GhPureBooleanRead (P x T : M.Domain) (s : Seed (M:=M) P x T) : Prop :=
  GhPureBooleanHit (la_model_zf_l T Z s.transitive)
    (⟨P,s.contains_left Z⟩ : (relativeModel Z T).Domain) ⟨x,s.contains_right Z⟩

/-- A fixed formula evaluated in L(P,x), with a single ordinal subset P. -/
def GhLocalInfinityBorel (R A : M.Domain) : Prop :=
  ∃ τ P, M.IsOrdinal τ ∧ M.MemberSubset P τ ∧
    ∀ x, M.mem x R → ∀ T (s : Seed (M:=M) P x T), M.mem x A ↔ GhPureBooleanRead Z P x T s

private theorem hit_iff {w z S m δ X H L B q C D P x : M.Domain} (hw : M.IsOmega w)
    (hz : ∀ i, ¬ M.mem i z) (fs : Fseq_space_d I w w S)
    (un : GhUnpackBoolean Z w z S P m δ X H L B q C D) :
    GhPureBooleanHit Z P x ↔ GhModeEval Z w z S m δ X H L B q C D x := by
  refine ⟨?_,fun ev => ⟨w,z,S,m,δ,X,H,L,B,q,C,D,hw,hz,fs,un,ev⟩⟩
  rintro ⟨v,o,s,_,_,_,_,_,_,_,_,_,hv,ho,ss,un',ev⟩
  obtain rfl : v=w := hv.eq_l Z.1 hw
  obtain rfl : o=z := Z.1.eq_of_empty_l ho hz
  obtain rfl : s=S := Z.1.eq_of_same_members _ _ fun a => (ss a).trans (fs a).symm
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := gh_unpack_boolean_unique Z un un'
  exact ev

theorem gh_pure_boolean_inner (inner : Im_d e.map) {w z S P x : N.Domain}
    {m δ X H L B q C D : M.Domain}
    (hw : N.IsOmega w) (hz : ∀ i, ¬ N.mem i z) (fs : Fseq_space_d J w w S)
    (od : M.IsOrdinal δ) (g : GhSmallDiagram (M:=M) δ (e.map S) X H L B)
    (packet : GhBooleanPacket Z (e.map w) (e.map z) (e.map S) (e.map P) m δ X H L B q C D) :
    GhPureBooleanHit W P x ↔
      GhModeEval Z (e.map w) (e.map z) (e.map S) m δ X H L B q C D (e.map x) := by
  obtain ⟨m',δ',X',H',L',B',q',C',D',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,un⟩ :=
    gh_boolean_packet_pull Z W e inner hw fs od packet
  have native := gh_infinitary_reflect Z W e g
  exact (hit_iff W hw hz fs un).trans
    (or_congr (and_congr (not_congr e.mem.symm) (gh_infinitary_hit_iff Z W e native.wf g.wf x w))
      (and_congr e.mem.symm (gh_infinitary_compare_iff Z W e native.wf g.wf)))

private theorem pure_of_mode {w z S m δ X H L B q C D R A : M.Domain}
    (hw : M.IsOmega w) (hz : ∀ i, ¬ M.mem i z) (zw : M.mem z w) (fs : Fseq_space_d I w w S)
    (om : M.IsOrdinal m) (od : M.IsOrdinal δ) (row : GhLocalBooleanRow (M:=M) δ S X H L B q)
    (ct : GhPrefixTable (M:=M) S C) (dt : GhPrefixTable (M:=M) S D)
    (read : ∀ x, M.mem x R → (M.mem x A ↔ GhModeEval Z w z S m δ X H L B q C D x)) :
    GhLocalInfinityBorel Z R A := by
  obtain ⟨τ,P,ot,sub,packet⟩ := gh_boolean_packet Z hw zw fs om od row ct dt
  refine ⟨τ,P,ot,sub,?_⟩
  intro x xr T s
  let L₀ := relativeModel Z T
  let V := la_model_zf_l T Z s.transitive
  let j := la_inner_l Z s.transitive
  let a : FullMap L₀ M := ⟨Subtype.val,j.inj,j.full⟩
  let p : L₀.Domain := ⟨P,s.contains_left Z⟩
  let y : L₀.Domain := ⟨x,s.contains_right Z⟩
  obtain ⟨v,hv⟩ := ZF.exists_omega V
  have hv' := image_omega_kp_l a.map a.inj a.full V K hv
  have same : a.map v=w := hv'.eq_l Z.1 hw
  obtain ⟨o,ho,_⟩ := hv.1.1
  have zero : a.map o=z := Z.1.eq_of_empty_l (fun i hi => ((a.full o i).mp hi).elim fun b h => ho b h.1) hz
  obtain ⟨f,ff⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP V)) V hv v
  have ff' := image_fseq_l V Z a.map a.inj a.full hv hv' ff
  rw [same] at ff'
  have seq : a.map f=S := Z.1.eq_of_same_members _ _ fun t => (ff' t).trans (fs t).symm
  have dec := gh_pure_boolean_inner Z V a j (P:=p) (x:=y) (m:=m) (q:=q) (C:=C) (D:=D)
    hv ho ff od (X:=X) (H:=H) (L:=L) (B:=B) (seq.symm ▸ row.graph)
    (by simpa only [same,zero,seq] using packet)
  rw [same,zero,seq] at dec
  exact (read x xr).trans dec.symm

theorem gh_compressed_boolean_pure {w R S θ A : M.Domain} (hw : M.IsOmega w)
    (ot : M.IsOrdinal θ) (fs : Fseq_space_d I w w S) (small : GhCompressedBoolean Z w R S θ A) :
    GhLocalInfinityBorel Z R A := by
  obtain ⟨δ,X,H,L,B,q,_,dt,row,mode⟩ := small
  obtain ⟨z,hz,zw⟩ := hw.1.1
  rcases mode with direct|⟨C,D,ct,dd,cmp⟩
  · have empty : GhPrefixTable (M:=M) S z := fun p pz => (hz p pz).elim
    refine pure_of_mode Z hw hz zw fs (hw.members_areOrdinals K z zw) (ot.mem dt) row empty empty ?_
    intro x xr
    exact (direct x xr).trans ⟨fun h => .inl ⟨hz z,h⟩,fun h => h.elim And.right (fun k => (hz z k.1).elim)⟩
  · refine pure_of_mode Z hw hz zw fs (hw.isOrdinal K) (ot.mem dt) row ct dd ?_
    intro x xr
    exact (cmp x xr).trans ⟨fun h => .inr ⟨zw,h⟩,fun h => h.elim (fun k => (k.1 zw).elim) And.right⟩

/-- Transfer infinity-Borel definitions in well-founded Boolean form
to actual two-parameter readings in the smaller model. -/
theorem gh_local_infinity_borel_of_diagram {w R S θ A : N.Domain}
    (inner : Im_d e.map) (nr : Baire_d J w R) (th : Theta J R θ)
    (fs : Fseq_space_d J w w S) (real : Baire_d I (e.map w) (e.map R)) (ad : AD_d I)
    (ar : N.MemberSubset A R) {κ T E C F root : M.Domain}
    (ord : M.IsOrdinal κ) (sub : M.MemberSubset T κ) (wf : Wf_rel_d T E) (rt : M.mem root T)
    (labels : ∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s (e.map S))
    (den : ∀ x, M.mem x (e.map R) → ∀ V, Bsem_d I T E C F x V → (M.mem x (e.map A) ↔ M.mem root V)) :
    GhLocalInfinityBorel W R A :=
  gh_compressed_boolean_pure W nr.1 th.1 fs
    (gh_infinitary_compression Z W e inner nr th fs real ad ar ord sub wf rt labels den)

#print axioms gh_pure_boolean_inner
#print axioms gh_compressed_boolean_pure
#print axioms gh_local_infinity_borel_of_diagram
end UltimateL.Intro.RankMarker
