import UltimateL_WoodinGHNormLabels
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

variable {B C D H U V L G N κ η p q x y : M.Domain}

/- The old finite evaluator accepts rank labels in its *literal*
slot and uses no HC constants. The table is still partial; padding
used below is only to transport uniqueness, never to infer an edge. -/
theorem gh_flat_step_with_labels (incl : GhFlatSub (M:=M) L G)
    (st : GhFlatStep (M:=M) w R z f g C L z D p x) :
    GhFlatStep (M:=M) w R z f g C G z D p x := by
  obtain ⟨i,iw,t,tr,r,v⟩ := st
  exact ⟨i,iw,t,tr,r,v.imp_left (fun ⟨a,b⟩ => ⟨a,incl _ _ b⟩)⟩

theorem gh_flat_hit_with_labels (incl : GhFlatSub (M:=M) L G)
    (st : GhFlatHit (M:=M) w R z f g C L z C p x) :
    GhFlatHit (M:=M) w R z f g C G z C p x :=
  ⟨st.1,st.2.1,fun Q cl => st.2.2 Q (fun a ar b bc s => cl a ar b bc
    (gh_flat_step_with_labels incl s))⟩

include real idx in
theorem gh_rank_table_single (ez : ∀ v, ¬ M.mem v z) (zw : M.mem z w)
    (one : ∃ t, M.mem t C)
    (sub : ∀ p x, Rd_entry_d p x L → M.mem x C)
    (single : ∀ p x y, Rd_entry_d p x L → Rd_entry_d p y L → x=y)
    (table : GhFlatTable (M:=M) w R z f g C L z C D) :
    ∀ p x y, Rd_entry_d p x D → Rd_entry_d p y D → x=y := by
  obtain ⟨t,tc⟩ := one
  obtainₛ (point) G,fn,gr := ⟪p ∈ R ↦ x ∈ C | rd_entry0_sat_l(p,x,L) ∨
    (GhEqual(x,t) ∧ ¬ ∃ y, rd_entry0_sat_l(p,y,L))⟫ using J
  case value =>
    intro p _
    by_cases h : ∃ y, Rd_entry_d p y L
    · obtain ⟨x,px⟩ := h
      refine ⟨x,sub _ _ px,.inl px,?_⟩
      rintro y (py|⟨_,no⟩)
      · exact single p _ _ px py
      · exact (no ⟨x,px⟩).elim
    · refine ⟨t,tc,.inr ⟨rfl,h⟩,?_⟩
      rintro y (py|⟨e,_⟩)
      · exact (h ⟨y,py⟩).elim
      · exact e.symm
  obtain ⟨T,tr⟩ := gh_flat_table_exists Z w R z f g C G z C
  have incl : GhFlatSub (M:=M) D T := by
    intro p x px
    obtain ⟨pr,xc,h⟩ := (table _ _).mp px
    apply (tr _ _).mpr
    refine ⟨pr,xc,fun Q cl => h Q ?_⟩
    rintro a ar y yc ⟨i,iw,u,ur,r,v⟩
    exact cl a ar y yc ⟨i,iw,u,ur,r,v.imp_left (fun ⟨n,uy⟩ => ⟨n,(gr _ _).mpr ⟨ur,.inl uy⟩⟩)⟩
  exact fun p x y px py => gh_flat_table_functional Z real idx ez zw fn tr p x y (incl _ _ px) (incl _ _ py)

include real idx in
set_option maxHeartbeats 1900000 in
theorem gh_rank_genuine_range (level : Ja_d (M:=M) S β C) (nz : ∃ i, M.mem i β)
    (onto : M.IsSetSurjectiveOnto J F R S)
    (names : ∀ i, M.mem i β → ∃ p, M.mem p R ∧ Rd_entry_d p i N)
    (labels : GhRankLabels (M:=M) w R z f g S F N β L)
    (table : GhFlatTable (M:=M) w R z f g C L z C D) :
    M.IsSetSurjectiveOnto J D R C := by
  let kp := ZF.models_kpi_l Z
  obtainₛ H,ran,_h,_hf,_edge := ⟪i ∈ β ↦ X | Relative.ja_value_sat_l(S,i,X)⟫ using J
  case total => exact fun i _ => Relative.ja_value_exists_l S kp i
  case unique => exact fun _ _ _ _ x y => Relative.ja_value_unique_l S kp x y
  obtainₛ U,un := ⟪S ∪ H⟫
  have flat X := (un X).trans (or_congr Iff.rfl (ran X))
  obtain ⟨rc,uc,least⟩ := rd_closure_spec_l kp (ja_flat_rudimentary Z level nz flat)
  obtainₛ V,vr := ⟪x ∈ C | ∃ p ∈ R, rd_entry0_sat_l(p,x,D)⟫
  have base : M.MemberSubset U V := by
    intro x xu
    obtain ⟨e,ne⟩ := num_exists_l K 0
    have ew := num_mem_l Z.1 real.1 ne
    have lit : ∃ p, M.mem p R ∧ Rd_entry_d p x L := by
      rcases (flat x).mp xu with xs | ⟨i,ib,ix⟩
      · obtain ⟨u,ur,ux⟩ := onto _ xs
        obtain ⟨p,pr,tag⟩ := gh_omega_route_onto (e:=z) Z real idx ew ur
        exact ⟨p,pr,(labels _ _).mpr ⟨pr,e,ew,u,ur,tag,.inl ⟨ne,ux⟩⟩⟩
      · obtain ⟨u,ur,ui⟩ := names i ib
        obtain ⟨j,nj⟩ := num_exists_l K 1
        have jw := num_mem_l Z.1 real.1 nj
        obtain ⟨p,pr,tag⟩ := gh_omega_route_onto (e:=z) Z real idx jw ur
        exact ⟨p,pr,(labels _ _).mpr ⟨pr,j,jw,u,ur,tag,.inr ⟨nj,i,ib,ui,ix⟩⟩⟩
    obtain ⟨p,pr,px⟩ := lit
    obtain ⟨a,ar,r⟩ := gh_omega_route_onto (e:=z) Z real idx ew pr
    have xc := uc x xu
    exact (vr _).mpr ⟨xc,a,ar,gh_flat_table_closed table a ar x xc ⟨e,ew,p,pr,r,.inl ⟨ne,px⟩⟩⟩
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

#print axioms gh_rank_table_single
#print axioms gh_rank_genuine_range
end UltimateL.Intro.RankMarker
