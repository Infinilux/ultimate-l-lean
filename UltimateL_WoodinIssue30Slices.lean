import UltimateL_WoodinIssue30GlueGraphs
/-!
# Issue 30: coherent rows give a single internal real and ordinal word

The ordinal word is formed from the actual second packet components
already bounded by four unions of S. No countable choice of ordinal
names, external standardness or inaccessible bound on S is used.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30Slice / issue30Slice_m (H n x r A R F) in M :=
  ⟪∃ t, entry_sat_l(n,t,H) ∧ Issue30Pack(t,x,r,A,R,F)⟫

section
variable {w S H : M.Domain} (C : Issue30Column Z w S H)
include C

theorem issue30_slice_info {n x r A R F : M.Domain}
    (row : Issue30Slice (M:=M) H n x r A R F) :
    M.mem n w ∧ Structure.IsSetFunctionFromTo I x n w ∧
    Structure.IsSetFunction I r ∧ Structure.IsDomainOf I n r ∧
    (∀ i α, Entry_d M i α r → M.IsOrdinal α) ∧ Issue30Plate Z w n A R F := by
  obtain ⟨t,nt,p⟩ := row
  obtain ⟨nw,ts,lev⟩ := C.member n t nt
  exact ⟨nw,C.typed t ts n nw x r A R F p (issue30_level_read lev p)⟩

theorem issue30_slice_above {i : M.Domain} (iw : M.mem i w) :
    ∃ n x r A R F, M.mem i n ∧ Issue30Slice (M:=M) H n x r A R F := by
  obtain ⟨n,t,ni,nt⟩ := C.high i iw
  obtain ⟨x,r,A,R,F,p,_⟩ := (C.member _ _ nt).2.2
  exact ⟨n,x,r,A,R,F,ni,t,nt,p⟩

theorem issue30_slice_extend {n x r A R F m y s B T D : M.Domain}
    (left : Issue30Slice (M:=M) H n x r A R F) (right : Issue30Slice (M:=M) H m y s B T D)
    (sub : M.MemberSubset n m) : M.MemberSubset x y ∧ M.MemberSubset r s ∧
    (∀ i, M.mem i n → (M.mem i A ↔ M.mem i B)) ∧
    (∀ i, M.mem i n → ∀ j, M.mem j n → (Entry_d M i j R ↔ Entry_d M i j T)) ∧
    ∀ i, M.mem i n → ∀ z z', Entry_d M i z F → Entry_d M i z' D → M.MemberSubset z z' := by
  obtain ⟨t,nt,p⟩ := left
  obtain ⟨u,mu,q⟩ := right
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p',q',out⟩ := C.grow n t m u nt mu sub
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_inj p p'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_inj q q'
  exact out

theorem issue30_real_word {L : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d I w w L) :
    ∃ h, Structure.IsSetFunctionFromTo I h w w ∧
      ∀ n x r A R F, Issue30Slice (M:=M) H n x r A R F → Structure.IsRestrictionOf I x h n := by
  obtainₛ B, un := ⟪w ∪ L⟫
  obtainₛ G, _rel, read := ⟪n, x ∈ B | ∃ r A R F, Issue30Slice(H,n,x,r,A,R,F)⟫ using I
  have eq (n x) : Entry_d M n x G ↔ ∃ r A R F, Issue30Slice (M:=M) H n x r A R F := by
    refine ⟨fun nx => ((read n x).mp nx).2.2,fun data => (read n x).mpr ?_⟩
    obtain ⟨r,A,R,F,row⟩ := data
    obtain ⟨nw,fx,_⟩ := issue30_slice_info Z C row
    exact ⟨(un _).mpr (.inl nw),(un _).mpr (.inr ((space _).mpr ⟨n,nw,fx⟩)),r,A,R,F,row⟩
  have words : Issue30Words Z w G := by
    constructor
    · intro n x nx
      obtain ⟨r,A,R,F,row⟩ := (eq _ _).mp nx
      obtain ⟨nw,fx,_⟩ := issue30_slice_info Z C row
      exact ⟨nw,fx⟩
    · intro i iw
      obtain ⟨n,x,r,A,R,F,ni,row⟩ := issue30_slice_above Z C iw
      exact ⟨n,x,ni,(eq n x).mpr ⟨r,A,R,F,row⟩⟩
    · intro n x m y nx my sub
      obtain ⟨_,_,_,_,left⟩ := (eq _ _).mp nx
      obtain ⟨_,_,_,_,right⟩ := (eq _ _).mp my
      exact (issue30_slice_extend Z C left right sub).1
  obtain ⟨h,fh,res⟩ := issue30_glue_words Z hw words
  exact ⟨h,fh,fun n x r A R F row => res n x ((eq _ _).mpr ⟨r,A,R,F,row⟩)⟩

theorem issue30_ord_word (hw : M.IsOmega w) :
    ∃ u, Structure.IsSetFunction I u ∧ Structure.IsDomainOf I w u ∧
    (∀ i α, Entry_d M i α u → M.IsOrdinal α) ∧
    ∀ n x r A R F, Issue30Slice (M:=M) H n x r A R F → Structure.IsRestrictionOf I r u n := by
  obtainₛ Q, q := ⟪⋃S⟫
  obtainₛ U, p := ⟪⋃Q⟫
  obtainₛ V, v := ⟪⋃U⟫
  obtainₛ W, e := ⟪⋃V⟫
  obtainₛ B, un := ⟪w ∪ W⟫
  obtainₛ G, _rel, read := ⟪n, r ∈ B | ∃ x A R F, Issue30Slice(H,n,x,r,A,R,F)⟫ using I
  have eq (n r) : Entry_d M n r G ↔ ∃ x A R F, Issue30Slice (M:=M) H n x r A R F := by
    refine ⟨fun nr => ((read n r).mp nr).2.2,fun data => (read n r).mpr ⟨?_,?_,data⟩⟩
    · obtain ⟨x,A,R,F,row⟩ := data
      exact (un _).mpr (.inl (issue30_slice_info Z C row).1)
    · obtain ⟨x,A,R,F,t,nt,z,y,_,⟨_,a,_,pa,oa⟩,⟨_,b,_,pb,ob⟩,_⟩ := data
      have ts := (C.member _ _ nt).2.1
      have zu := (p z).mpr ⟨a,(q a).mpr ⟨t,ts,(oa a).mpr (.inr rfl)⟩,(pa z).mpr (.inr rfl)⟩
      have rw := (e r).mpr ⟨b,(v b).mpr ⟨z,zu,(ob b).mpr (.inr rfl)⟩,(pb r).mpr (.inl rfl)⟩
      exact (un _).mpr (.inr rw)
  obtain ⟨u,fn,dom,ent,res⟩ := issue30_glue_graphs Z (H:=G) hw (by
    intro n r nr
    obtain ⟨_,_,_,_,row⟩ := (eq _ _).mp nr
    obtain ⟨nw,_,fr,dr,_⟩ := issue30_slice_info Z C row
    exact ⟨nw,fr,dr⟩) (by
    intro i iw
    obtain ⟨n,x,r,A,R,F,ni,row⟩ := issue30_slice_above Z C iw
    exact ⟨n,r,ni,(eq n r).mpr ⟨x,A,R,F,row⟩⟩) (by
    intro n r m s nr ms sub
    obtain ⟨_,_,_,_,left⟩ := (eq _ _).mp nr
    obtain ⟨_,_,_,_,right⟩ := (eq _ _).mp ms
    exact (issue30_slice_extend Z C left right sub).2.1)
  refine ⟨u,fn,dom,?_,fun n x r A R F row => res n r ((eq _ _).mpr ⟨x,A,R,F,row⟩)⟩
  intro i α ia
  obtain ⟨n,r,nr,ar⟩ := (ent i α).mp ia
  obtain ⟨_,_,_,_,row⟩ := (eq _ _).mp nr
  exact (issue30_slice_info Z C row).2.2.2.2.1 _ _ ar
end

#print axioms issue30_real_word
#print axioms issue30_ord_word
end UltimateL.Intro.WeakCollapse
