import UltimateL_WoodinGHFlatTermAlgebra
/-! Surjectivity onto the genuine Jensen stage and continuity of the
common partial evaluator under directed limits of allowed constants.
These are assertions inside the possibly externally ill-founded model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

variable {B C D G H U p q x y : M.Domain}

include Z in
theorem gh_flat_closed_stage (level : Ja_d (M:=M) S β T) (nz : ∃ i, M.mem i β) :
    Rd_closed_d T := by
  obtainₛ H,ran,_h,_hf,_edge := ⟪i ∈ β ↦ X | Relative.ja_value_sat_l(S,i,X)⟫ using J
  case total => exact fun i _ => Relative.ja_value_exists_l S (ZF.models_kpi_l Z) i
  case unique => exact fun _ _ _ _ x y => Relative.ja_value_unique_l S (ZF.models_kpi_l Z) x y
  obtainₛ U,un := ⟪S ∪ H⟫
  exact (rd_closure_spec_l (ZF.models_kpi_l Z)
    (ja_flat_rudimentary Z level nz (fun X => (un X).trans (or_congr Iff.rfl (ran X))))).1

include real idx in
set_option maxHeartbeats 2100000 in
theorem gh_flat_genuine_range (zw : M.mem z w) (hΩ : M.IsHartogsNumber J Ω w)
    (level : Ja_d (M:=M) S Ω C) (onto : M.IsSetSurjectiveOnto J F R S)
    (table : GhFlatTable (M:=M) w R z f g S F Ω C D) :
    M.IsSetSurjectiveOnto J D R C := by
  let kp := ZF.models_kpi_l Z
  have lim := co_hartogs_omega_limit_l K real.1 hΩ
  obtainₛ H,ran,_h,_hf,_edge := ⟪i ∈ Ω ↦ X | Relative.ja_value_sat_l(S,i,X)⟫ using J
  case total => exact fun i _ => Relative.ja_value_exists_l S kp i
  case unique => exact fun _ _ _ _ x y => Relative.ja_value_unique_l S kp x y
  obtainₛ U,un := ⟪S ∪ H⟫
  have flat X := (un X).trans (or_congr Iff.rfl (ran X))
  have cl := ja_flat_rudimentary Z level lim.2.1 flat
  obtain ⟨rc,uc,least⟩ := rd_closure_spec_l kp cl
  obtainₛ V,vr := ⟪x ∈ C | ∃ p ∈ R, rd_entry0_sat_l(p,x,D)⟫
  have base : M.MemberSubset U V := by
    intro x xu
    have xc := uc x xu
    apply (vr x).mpr
    refine ⟨xc,?_⟩
    rcases (flat x).mp xu with xs | ⟨i,io,ix⟩
    · obtain ⟨u,ur,ux⟩ := onto _ xs
      obtain ⟨e,ne⟩ := num_exists_l K 0
      have ew := num_mem_l Z.1 real.1 ne
      obtain ⟨a,ar,tag⟩ := gh_omega_route_onto (e:=z) Z real idx ew ur
      exact ⟨a,ar,gh_flat_table_closed table a ar x xc ⟨e,ew,u,ur,tag,.inl ⟨ne,ux⟩⟩⟩
    · obtain ⟨u,ur,ui⟩ := gh_hc_leaf_onto Z real idx zw hΩ io
      obtain ⟨e,ne⟩ := num_exists_l K 1
      have ew := num_mem_l Z.1 real.1 ne
      obtain ⟨a,ar,tag⟩ := gh_omega_route_onto (e:=z) Z real idx ew ur
      exact ⟨a,ar,gh_flat_table_closed table a ar x xc ⟨e,ew,u,ur,tag,.inr (.inl ⟨ne,i,io,ui,ix⟩)⟩⟩
  have sat : Rd_closed_d V := by
    intro k a b c av bv cv t op
    obtain ⟨ac,p,pr,pa⟩ := (vr _).mp av
    obtain ⟨bc,q,qr,qb⟩ := (vr _).mp bv
    obtain ⟨cc,r,rr,rc'⟩ := (vr _).mp cv
    have tc := rc k a b c ac bc cc t op
    have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
    obtain ⟨v,qv⟩ := gh_codePair_exists Z real.1 idx (rf q qr) (rf r rr)
    obtain ⟨u,pu⟩ := gh_codePair_exists Z real.1 idx (rf p pr) qv.1
    have ur := (real.2 _).mpr (fn0_function_l K pu.1)
    obtain ⟨e,ne⟩ := num_exists_l K (pc_tag_l k + 2)
    have ew := num_mem_l Z.1 real.1 ne
    obtain ⟨h,hr,tag⟩ := gh_omega_route_onto (e:=z) Z real idx ew ur
    exact (vr _).mpr ⟨tc,h,hr,gh_flat_table_closed table h hr t tc ⟨e,ew,u,ur,tag,.inr (.inr
      ⟨k,rd_menu_mem_l k,ne,p,pr,v,(real.2 _).mpr (fn0_function_l K qv.1),q,qr,r,rr,pu,qv,a,b,c,pa,qb,rc',op⟩)⟩⟩
  exact fun x xc => ((vr x).mp (least V sat base x xc)).2

theorem gh_flat_hit_mono {B' : M.Domain} (bb : M.MemberSubset B B')
    (v : GhFlatHit (M:=M) w R z f g S F B C p x) :
    GhFlatHit (M:=M) w R z f g S F B' C p x :=
  ⟨v.1,v.2.1,fun Q cl => v.2.2 Q fun a ar y yc s => cl a ar y yc
    (gh_flat_step_mono bb (fun _ _ => id) s)⟩

include Z in
theorem gh_flat_pair_bound {i j : M.Domain} (ord : M.IsOrdinal Ω)
    (hi : M.mem i Ω) (hj : M.mem j Ω) (ip : GhFlatHit (M:=M) w R z f g S F i C p x)
    (jq : GhFlatHit (M:=M) w R z f g S F j C q y) :
    ∃ k, M.mem k Ω ∧ GhFlatHit (M:=M) w R z f g S F k C p x ∧ GhFlatHit (M:=M) w R z f g S F k C q y := by
  rcases KP.ordinal_trichotomy_l K (ord.mem hi) (ord.mem hj) with rfl|lt|gt
  · exact ⟨i,hi,ip,jq⟩
  · exact ⟨j,hj,gh_flat_hit_mono ((ord.mem hj).transitive _ lt) ip,jq⟩
  · exact ⟨i,hi,ip,gh_flat_hit_mono ((ord.mem hi).transitive _ gt) jq⟩

include Z in
set_option maxHeartbeats 2000000 in
theorem gh_flat_hit_limit (lim : M.IsLimitOrdinal Ω) :
    GhFlatHit (M:=M) w R z f g S F Ω C p x ↔ ∃ b, M.mem b Ω ∧ GhFlatHit (M:=M) w R z f g S F b C p x := by
  refine ⟨fun hit => ?_,fun ⟨b,bo,bh⟩ => gh_flat_hit_mono (lim.1.transitive b bo) bh⟩
  obtainₛ V,vr := ⟪R ∪ C⟫
  obtainₛ Q,_rel,qr := ⟪a,y ∈ V | ∃ b ∈ Ω, GhFlatHit(w,R,z,f,g,S,F,b,C,a,y)⟫ using J
  have cl : GhFlatClosed (M:=M) w R z f g S F Ω C Q := by
    intro a ar y yc s
    refine (qr _ _).mpr ⟨(vr _).mpr (.inl ar),(vr _).mpr (.inr yc),?_⟩
    obtain ⟨i,iw,t,tr,tag,body⟩ := s
    rcases body with leaf | ⟨one,l,lo,tl,ly⟩ | ⟨k,km,kn,r,rr,u,ur,b,br,c,cr,ru,bc,v,h,d,rv,bh,cd,op⟩
    · obtain ⟨j,jo⟩ := lim.2.1
      exact ⟨j,jo,ar,yc,fun W cl => cl a ar y yc ⟨i,iw,t,tr,tag,.inl leaf⟩⟩
    · obtain ⟨j,jo,lj⟩ := lim.2.2 _ lo
      exact ⟨j,jo,ar,yc,fun W cl => cl a ar y yc ⟨i,iw,t,tr,tag,.inr (.inl ⟨one,l,lj,tl,ly⟩)⟩⟩
    · obtain ⟨l,lo,n⟩ := ((qr _ _).mp rv).2.2
      obtain ⟨m,mo,o⟩ := ((qr _ _).mp bh).2.2
      obtain ⟨j,jo,p⟩ := ((qr _ _).mp cd).2.2
      obtain ⟨i',io',n',o'⟩ := gh_flat_pair_bound Z lim.1 lo mo n o
      rcases KP.ordinal_trichotomy_l K (lim.1.mem io') (lim.1.mem jo) with eq|lt|gt
      · subst j
        exact ⟨i',io',ar,yc,fun W cl => cl a ar y yc ⟨i,iw,t,tr,tag,.inr (.inr
          ⟨k,km,kn,r,rr,u,ur,b,br,c,cr,ru,bc,v,h,d,n'.2.2 W cl,o'.2.2 W cl,p.2.2 W cl,op⟩)⟩⟩
      · have nj := gh_flat_hit_mono ((lim.1.mem jo).transitive _ lt) n'
        have oj := gh_flat_hit_mono ((lim.1.mem jo).transitive _ lt) o'
        exact ⟨j,jo,ar,yc,fun W cl => cl a ar y yc ⟨i,iw,t,tr,tag,.inr (.inr
          ⟨k,km,kn,r,rr,u,ur,b,br,c,cr,ru,bc,v,h,d,nj.2.2 W cl,oj.2.2 W cl,p.2.2 W cl,op⟩)⟩⟩
      · have pj := gh_flat_hit_mono ((lim.1.mem io').transitive _ gt) p
        exact ⟨i',io',ar,yc,fun W cl => cl a ar y yc ⟨i,iw,t,tr,tag,.inr (.inr
          ⟨k,km,kn,r,rr,u,ur,b,br,c,cr,ru,bc,v,h,d,n'.2.2 W cl,o'.2.2 W cl,pj.2.2 W cl,op⟩)⟩⟩
  exact ((qr p x).mp (hit.2.2 Q cl)).2.2

#print axioms gh_flat_genuine_range
#print axioms gh_flat_hit_limit
end UltimateL.Intro.RankMarker
