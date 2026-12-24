import UltimateL_WoodinGHInfinitaryCompare
import UltimateL_WoodinGHLarsonBooleanSource

/-! Finite supports for a prefix-output table. A cylinder in the
output pulls back to the exact union of its input cylinders, even
for a table that is not assumed to give a total real-valued function.
All finiteness and witness collection takes place in the model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonPrefixSupport / ghLarsonPrefixSupport_m (Words C u p) in M :=
  ⟪∃ s ∈ Words, ∃ t ∈ Words, rd_entry0_sat_l(s,t,C) ∧ s ⊆ u ∧ p ∈ t⟫

set_predicate GhLarsonPrefixForces / ghLarsonPrefixForces_m (Words C u s) in M :=
  ⟪∀ p ∈ s, GhLarsonPrefixSupport(Words,C,u,p)⟫

set_predicate GhLarsonPrefixPart / ghLarsonPrefixPart_m (w Words C u s n) in M :=
  ⟪∀ p ∈ s, ∀ i ∈ n, ∀ j ∈ w, kpair0_sat_l(p,i,j) →
    GhLarsonPrefixSupport(Words,C,u,p)⟫

set_predicate GhLarsonPrefixHasPart / ghLarsonPrefixHasPart_m (w Words C x s n) in M :=
  ⟪∃ u ∈ Words, u ⊆ x ∧ GhLarsonPrefixPart(w,Words,C,u,s,n)⟫

theorem gh_larson_prefix_support_up {Words C u v p : M.Domain}
    (uv : M.MemberSubset u v) (h : GhLarsonPrefixSupport (M:=M) Words C u p) :
    GhLarsonPrefixSupport (M:=M) Words C v p := by
  obtain ⟨s,ss,t,tt,st,su,pt⟩ := h
  exact ⟨s,ss,t,tt,st,fun a h => uv a (su a h),pt⟩

theorem gh_larson_prefix_comparable {w Words x u v : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w Words)
    (xf : M.IsSetFunctionFromTo J x w w)
    (uw : M.mem u Words) (vw : M.mem v Words)
    (ux : M.MemberSubset u x) (vx : M.MemberSubset v x) :
    M.MemberSubset u v ∨ M.MemberSubset v u := by
  obtain ⟨i,iw,ui⟩ := (fs u).mp uw
  obtain ⟨j,jw,vj⟩ := (fs v).mp vw
  have ur := (ds_restrict_iff_l J ui xf.1).mpr ux
  have vr := (ds_restrict_iff_l J vj xf.1).mpr vx
  have smaller {a b i j : M.Domain} (af : M.IsSetFunctionFromTo J a i w)
      (ar : M.IsRestrictionOf J a x i) (br : M.IsRestrictionOf J b x j)
      (ij : M.MemberSubset i j) : M.MemberSubset a b := by
    intro p pa
    obtain ⟨k,l,pr⟩ := af.1.1 p pa
    obtain ⟨ki,kl⟩ := (ar.2 k l).mp ⟨p,pr,pa⟩
    obtain ⟨q,qr,qb⟩ := (br.2 k l).mpr ⟨ij k ki,kl⟩
    exact (J.unique qr pr) ▸ qb
  rcases KP.ordinal_trichotomy_l K (hw.members_areOrdinals K i iw) (hw.members_areOrdinals K j jw) with eq|lt|gt
  · exact .inl (smaller ui ur vr (fun _ ki => eq ▸ ki))
  · exact .inl (smaller ui ur vr ((hw.members_areOrdinals K j jw).transitive.memberSubset lt))
  · exact .inr (smaller vj vr ur ((hw.members_areOrdinals K i iw).transitive.memberSubset gt))

set_option maxHeartbeats 1600000 in
theorem gh_larson_prefix_forces_iff {w Words C x y s : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w Words)
    (xf : M.IsSetFunctionFromTo J x w w) (sw : M.mem s Words)
    (out : GhPrefixOutput (M:=M) Words C x y) :
    M.MemberSubset s y ↔
      ∃ u, M.mem u Words ∧ M.MemberSubset u x ∧ GhLarsonPrefixForces (M:=M) Words C u s := by
  constructor
  · intro sy
    obtain ⟨len,lw,sl⟩ := (fs s).mp sw
    have P (n : M.Domain) (nw : M.mem n w) := by
      apply hw.induction (fun n => GhLarsonPrefixHasPart (M:=M) w Words C x s n) _ _ _ n nw
      · obtainₛ Q,rr := ⟪n ∈ w | GhLarsonPrefixHasPart(w,Words,C,x,s,n)⟫
        exact ⟨Q,rr⟩
      · intro z empty
        have zw := hw.empty_mem_l Z.1 empty
        obtain ⟨u,uf,ur,_⟩ := ds_prefix_l J Z hw xf zw
        exact ⟨u,(fs u).mpr ⟨z,zw,uf⟩,(ds_restrict_iff_l J uf xf.1).mp ur,
          fun _ _ i iz => (empty i iz).elim⟩
      · intro n nw ih m mn
        obtain ⟨u,uw,ux,pu⟩ := ih
        by_cases d : M.mem n len
        · obtain ⟨a,aw,na⟩ := sl.2.2 n d
          obtain ⟨p,np,ps⟩ := na
          obtain ⟨v,vw,t,tw,vt,vx,pt⟩ := (out p).mp (sy p ps)
          have new : GhLarsonPrefixSupport (M:=M) Words C v p :=
            ⟨v,vw,t,tw,vt,fun _ h => h,pt⟩
          obtain ⟨b,bw,bx,ub,vb⟩ : ∃ b, M.mem b Words ∧ M.MemberSubset b x ∧
              M.MemberSubset u b ∧ M.MemberSubset v b := by
            rcases gh_larson_prefix_comparable Z hw fs xf uw vw ux vx with uv|vu
            · exact ⟨v,vw,vx,uv,fun _ h => h⟩
            · exact ⟨u,uw,ux,fun _ h => h,vu⟩
          refine ⟨b,bw,bx,?_⟩
          intro q qs i im j jw qij
          rcases (mn i).mp im with ii|in'
          · exact gh_larson_prefix_support_up ub (pu q qs i ii j jw qij)
          · have eqi := Z.1.eq_of_same_members i n in'
            subst i
            have eq := sl.1.2 n j a ⟨q,qij,qs⟩ ⟨p,np,ps⟩
            subst j
            obtain rfl := J.unique qij np
            exact gh_larson_prefix_support_up vb new
        · refine ⟨u,uw,ux,?_⟩
          intro p ps i im j jw pij
          rcases (mn i).mp im with ii|in'
          · exact pu p ps i ii j jw pij
          · have eqi := Z.1.eq_of_same_members i n in'
            subst i
            exact (d (sl.input_mem_of_pairMember ⟨p,pij,ps⟩)).elim
    obtain ⟨u,uw,ux,up⟩ := P len lw
    refine ⟨u,uw,ux,?_⟩
    intro p ps
    obtain ⟨i,j,pr⟩ := sl.1.1 p ps
    have row : Rd_entry_d i j s := ⟨p,pr,ps⟩
    exact up p ps i (sl.input_mem_of_pairMember row) j (sl.output_mem_of_pairMember row) pr
  · rintro ⟨u,_,ux,force⟩ p ps
    exact (out p).mpr (gh_larson_prefix_support_up ux (force p ps))

#print axioms gh_larson_prefix_forces_iff
end UltimateL.Intro.RankMarker
