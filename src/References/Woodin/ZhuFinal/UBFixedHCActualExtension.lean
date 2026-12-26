import UBFixedMarkerCover
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2000000

/-- Genuine new countable Ready model containing an arbitrary old
transitive countable set (the literal elements survive). No claim
that its old real anchor is the new real anchor. -/
theorem vp_fixed_hc_literal_extension {w R θ A S x H B : M.Domain}
    (real : Baire_d I w R) (dc : Dc_d I w) (th : Theta I R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (all : ∀y,La_d S y) (xr : M.mem x R) (od : Od_d x)
    (hr : M.MemberSubset H R) (hc : M.CardinalLessOrEqual I H w)
    (xh : M.mem x H) (bt : M.TransitiveSet B)
    (bc : HCActual (M:=M) w B) :
    ∃C R' S' X F A',M.TransitiveSet C∧HCActual (M:=M) w C∧
      M.mem B C∧M.MemberSubset B C∧
      Seed (M:=M) A' R' S'∧M.MemberSubset A' R'∧M.mem w C∧
      (∀r,M.mem r R' ↔ M.mem r C∧Fn0_d w w r)∧
      M.MemberSubset H R'∧M.MemberSubset R' R∧M.mem R' C∧Mc_iso_d X C F∧
      (∃sC : M.mem S' C,GhReadyAt (M:=M) S' C sC)∧
      GhNativeRootDecoder (M:=M) C x decode∧
      (∀v,M.mem v B→Rd_entry_d v v F)∧Rd_entry_d B B F := by
  obtain ⟨P,pr⟩ := KP.exists_insert K B B
  have bp := (pr B).mpr (.inr rfl)
  have pt : M.TransitiveSet P := by
    intro a ap b ba
    exact (pr b).mpr (.inl (((pr a).mp ap).elim (fun ab=>bt a ab b ba) (fun e=>e ▸ ba)))
  have pc := ZF.countable_insert_l I Z real.1 (vp_hc_actual_countable Z bc) pr
  obtain ⟨f,ff,fo⟩ := vp_counted_baire_cover Z real pc bp
  obtain ⟨g,gf,go⟩ := seed_surjected_by_reals Z real ar seed
  obtain ⟨Q,qu⟩ := KP.exists_unionOfTwo K S P
  have qt : M.TransitiveSet Q := by
    intro a aq b ba
    exact (qu b).mpr (((qu a).mp aq).elim (fun h=>.inl (seed.transitive a h b ba)) (fun h=>.inr (pt a h b ba)))
  obtain ⟨h,hf,ho⟩ := vp_baire_union_surj Z real qu gf go ff fo
  obtain ⟨L,lr⟩ := KP.exists_insert K Q S
  have lt : M.TransitiveSet L := by
    intro a al b ba
    exact (lr b).mpr (.inl (((lr a).mp al).elim (fun h=>qt a h b ba) (fun e=> (qu b).mpr (.inl (e ▸ ba)))))
  have sl := (lr S).mpr (.inr rfl)
  obtain ⟨U,ur⟩ := KP.exists_singleton K S
  have su := (ur S).mpr rfl
  obtain ⟨u,uf,uu⟩ := ZF.exists_constantFunction Z I (source:=R) su
  have uo : M.IsSetSurjectiveOnto I u R U := by
    intro y yu
    obtain ⟨r,rr⟩ := UltimateL.Intro.Remark44.distinct Z real |>.imp (fun r => fun ⟨rr,_,_,_⟩ => rr)
    have ys := (ur y).mp yu
    exact ⟨r,rr,(uu r y).mpr ⟨rr,ys⟩⟩
  have lu : M.IsUnionOfTwo L Q U := fun v=>(lr v).trans
    ⟨fun h=>h.elim Or.inl (fun e=>.inr ((ur v).mpr e)),
     fun h=>h.elim Or.inl (fun e=>.inr ((ur v).mp e))⟩
  obtain ⟨G,Gf,Go⟩ := vp_baire_union_surj Z real lu hf ho uf uo
  obtain ⟨β,T,J,_,_,_,tt,lT,_,_,⟨st,ready⟩,root⟩ :=
    gh_ready_original_root_above_segment Z real th ar seed all xr od lt sl Gf Go
  have pT : M.MemberSubset P T := fun v vp=>lT v ((lr v).mpr (.inl ((qu v).mpr (.inr vp))))
  have rT : M.mem R T := by
    obtain ⟨p,hp,tc⟩ := seed
    exact tt p (tt S st p tc.2.1) R ((hp R).mpr (.inr rfl))
  obtain ⟨C,R',S',X,F,A',ct,cc,sd,sub,wc,rr,hR,rsub,rC,_,iso,rf,sf,readyC,rootC,mark,fix⟩ :=
    countable_fixed_real_seed_ready_hull_with_markers Z real dc ar seed hr hc xh tt rT st ready root pt pc pT
  exact ⟨C,R',S',X,F,A',ct,cc,mark B bp,fun v vb=>mark v ((pr v).mpr (.inl vb)),
    sd,sub,wc,rr,hR,rsub,rC,iso,readyC,rootC,fun v vb=>fix v ((pr v).mpr (.inl vb)),fix B bp⟩

#print axioms vp_fixed_hc_literal_extension
end UltimateL.RouteCol
