import UltimateL_WoodinSTBooleanDiagonal
import UltimateL_WoodinGHTracedScaleSource

/-! Actual trace source for the disjoint cells.  Diagonalize in N,
represent that one set in the same-real AD overmodel, prune and cut
there, and descend the first wide row. This is a δ-sized row, NOT
yet a proof that each individual first-hit cell has a <δ code. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Category

variable {w R θ δ S A X H L B q : M.Domain}

def GhSTFirstHits (R δ S : M.Domain) : Prop :=
  ∃ X H L B q, GhLocalBooleanRow (M:=M) δ S X H L B q ∧
    ∀ i, M.mem i δ → ∃ x, M.mem x R ∧ GhBooleanRowFirst Z X H L B q x i

section Descent
variable {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

set_option maxHeartbeats 2000000 in
theorem gh_st_descend_first_hits {w R θ δ S A : N.Domain} {α Q F T : M.Domain}
    (nr : Baire_d I w R) (th : Theta I R θ)
    (wd : N.mem w δ) (dt : N.mem δ θ) (fs : Fseq_space_d I w w S)
    (no : GhSTNotRow W w R δ S A)
    (real : Baire_d J (e.map w) (e.map R)) (ad : AD_d J)
    (op : M.IsOrdinal α) (prod : M.IsCartesianProduct J Q (e.map w) α)
    (seq : Fseq_space_d J (e.map w) Q F) (tree : Tree_d (M:=M) F T)
    (proj : ∀ x, Tp_projection_d J (e.map w) (e.map w) Q F T x ↔ M.mem x (e.map A)) :
    GhSTFirstHits W R δ S := by
  have words := image_fseq_l W Z e.map e.inj e.full nr.1 real.1 fs
  obtain ⟨κ,U,E,C,P,root,ord,g,rt,den⟩ := gh_projection_boolean_diagram Z real words op prod seq tree
  have labels a s (_ : M.mem a U) (as' : Rd_entry_d a s P) : M.mem s (e.map S) := by
    obtain ⟨p,pr,pb⟩ := as'
    obtain ⟨_,_,_,ss,pr'⟩ := g.labels p pb
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
    exact ss
  have od := th.1.mem dt
  have od' := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp od
  obtain ⟨G,wg,read,sem,_⟩ :=
    gh_infinitary_boolean_prune Z (R:=e.map R) (N:=C) (F:=P) ord g.nodes g.wf
  obtain ⟨D,nu,cut⟩ := gh_infinitary_cut Z ord g.nodes wg od' rt
  rcases cut with ru|⟨a,h,_,ix,edges,initial⟩
  · obtain ⟨h,fh,law⟩ := ZF.exists_constantFunction Z J (source:=e.map δ) rt
    obtain ⟨X,H,L,B,q,row,hit⟩ := gh_infinitary_local_row Z W e nr th wd dt fs real ad
      (C:=C) ord g.nodes wg labels nu fh (fun i b ib => ((law i b).mp ib).2.symm ▸ ru)
    exfalso
    apply no X H L B q row
    intro x xr
    obtain ⟨V,v,_⟩ := bsem_exists_unique_l J Z g.wf C P (e.map x)
    have rr := e.mem.mpr xr
    exact e.mem.symm.trans ((proj _).symm.trans ((den _ rr V v).trans
      (hit x V ((sem _ rr V).mp v) w root ((law _ _).mpr ⟨e.mem.mpr wd,rfl⟩)).symm))
  obtain ⟨X,H,L,B,q,row,hit⟩ := gh_infinitary_local_row Z W e nr th wd dt fs real ad
    (C:=C) ord g.nodes wg labels nu ix.1 (fun i b ib => (edges i b ib).1)
  refine ⟨X,H,L,B,q,row,?_⟩
  intro i hi
  obtain ⟨b,_,ib⟩ := ix.1.2.2 _ (e.mem.mpr hi)
  obtain ⟨_,x,xr,_,_,V,ev,bv,first⟩ := (read b a).mp (edges _ b ib).2
  obtain ⟨y,yr,rfl⟩ := (e.full R x).mp xr
  have gv := (sem _ xr V).mp ev
  refine ⟨y,yr,(hit y V gv i b ib).mpr bv,?_⟩
  intro j ji jy
  obtain ⟨c,ct,jc⟩ := ix.1.2.2 _ (e.mem.mpr (od.transitive i hi j ji))
  have ca := (edges _ c jc).2
  have cb := (initial _ b ib c ct ca).mpr ⟨_,e.mem.mpr ji,jc⟩
  obtain ⟨_,_,_,_,ce,_⟩ := (read c a).mp ca
  exact first c cb ct ce ((hit y V gv j c jc).mp jy)

end Descent

theorem gh_st_first_cells (od : M.IsOrdinal δ)
    (hits : ∀ i, M.mem i δ → ∃ x, M.mem x R ∧ GhBooleanRowFirst Z X H L B q x i) :
    ∃ W, GhSTCells (M:=M) R δ W ∧ ∀ i x, Rd_entry_d i x W ↔
      M.mem i δ ∧ M.mem x R ∧ GhBooleanRowFirst Z X H L B q x i := by
  obtainₛ U,un := ⟪δ ∪ R⟫
  obtainₛ W,_rel,read := ⟪i,x ∈ U | i ∈ δ ∧ x ∈ R ∧ GhBooleanRowFirst(X,H,L,B,q,x,i)⟫ using J
  have law i x : Rd_entry_d i x W ↔ M.mem i δ ∧ M.mem x R ∧ GhBooleanRowFirst Z X H L B q x i :=
    ⟨fun ix => ((read i x).mp ix).2.2,
      fun h => (read i x).mpr ⟨(un i).mpr (.inl h.1),(un x).mpr (.inr h.2.1),h⟩⟩
  refine ⟨W,⟨?_,?_⟩,law⟩
  · intro i hi
    obtain ⟨x,xr,hit⟩ := hits i hi
    exact ⟨x,xr,(law i x).mpr ⟨hi,xr,hit⟩⟩
  intro x _ i hi j hj ix jx
  obtain ⟨_,_,hit,ni⟩ := (law i x).mp ix
  obtain ⟨_,_,hit',nj⟩ := (law j x).mp jx
  rcases od.compare_eq_l Z.1 hi hj with eq|ij|ji
  · exact eq
  · exact (nj i ij hit).elim
  exact (ni j ji hit').elim

set_option maxHeartbeats 2300000 in
theorem gh_st_trace_first_hits : GhTraced fun {N} W R => ∀ w θ δ S,
    Baire_d (kp_pair_l (ZF.modelsKP W)) w R → Theta (kp_pair_l (ZF.modelsKP W)) R θ →
    N.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP W)) w δ → N.mem w δ → N.mem δ θ →
    Fseq_space_d (kp_pair_l (ZF.modelsKP W)) w w S → GhSTFirstHits W R δ S := by
  intro V C cnt pc tr v R A S outer sub ub seed D w θ δ Words real th inf wd dt fs
  let W := la_model_zf_l S D seed.transitive
  obtain ⟨u,U,Γ,nr,top,trace⟩ := (satisfies_trace D).mp tr
  obtain rfl : u = v := nr.1.eq_l C.1 outer.1
  obtain rfl : U = R := baire_unique_l (pairs C) C.1 nr outer
  obtain ⟨p,T,pair,tc,_⟩ := show Trace (M:=V) U Γ from trace
  have big : Seed (M:=V) Γ U T := ⟨p,fun x => (pair x).trans or_comm,tc⟩
  let WD := la_model_zf_l T D big.transitive
  obtain ⟨m,_,_,ad,w',nr',hi,sus⟩ := gh_trace_pointwise_cover C cnt pc nr top trace sub ub seed big
  obtain rfl : w=w' := real.1.eq_l W.1 nr'.1
  obtain ⟨B,br,no⟩ := gh_st_boolean_diagonal W nr' (gh_trace_ad V C cnt pc tr nr sub ub seed) th inf dt fs
  obtain ⟨bu,get⟩ := sus B br
  have bs : V.MemberSubset B.val U := (image_subset_iff_l _
    (la_inner_l D seed.transitive).inj (la_inner_l D seed.transitive).full).mpr br
  obtain ⟨α,Q,F,Z',op,prod,seq,tree,proj⟩ := get (gh_ub_scale C cnt pc nr bs bu)
  exact gh_st_descend_first_hits WD W m nr' th wd dt fs no hi ad op prod seq tree proj

#print axioms gh_st_descend_first_hits
#print axioms gh_st_first_cells
#print axioms gh_st_trace_first_hits
end UltimateL.Intro.RankMarker
