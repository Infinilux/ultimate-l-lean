import ColumnPresentedGraphRename
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate VpBackForth / vp_back_forth_m (B E B' E' H) in M :=
  ⟪∀i j,rd_entry0_sat_l(i,j,H)→i∈B∧j∈B'∧
    (∀u∈B,rd_entry0_sat_l(u,i,E)→∃v∈B',rd_entry0_sat_l(v,j,E')∧rd_entry0_sat_l(u,v,H))∧
    (∀v∈B',rd_entry0_sat_l(v,j,E')→∃u∈B,rd_entry0_sat_l(u,i,E)∧rd_entry0_sat_l(u,v,H))⟫

/- Two actual well-founded transitive collapses assign the same value
to any related pair of labels in a genuine back-and-forth relation.
The foundation argument is internal, not external well-foundedness. -/
include Z in
set_option maxHeartbeats 2200000 in
theorem vp_bisim_equal {B E C F B' E' C' F' H : M.Domain}
    (i₁ : Wc_iso_d B E C F) (i₂ : Wc_iso_d B' E' C' F') (bf : VpBackForth B E B' E' H)
    {i j x y} (ij : Rd_entry_d i j H) (ix : Rd_entry_d i x F) (jy : Rd_entry_d j y F') :
    x=y := by
  apply Classical.byContradiction
  intro no
  have ff := fn0_function_l K i₁.function
  have gg := fn0_function_l K i₂.function
  obtainₛ V,law := ⟪x∈C | ∃i∈B,∃j∈B',∃y∈C',rd_entry0_sat_l(i,j,H)∧
    rd_entry0_sat_l(i,x,F)∧rd_entry0_sat_l(j,y,F')∧x≠y⟫
  have xV := (law x).mpr ⟨ff.output_mem_of_pairMember ix,i,ff.input_mem_of_pairMember ix,j,
    gg.input_mem_of_pairMember jy,y,gg.output_mem_of_pairMember jy,ij,ix,jy,no⟩
  obtain ⟨a,av,min⟩ := KP.mem_minimal_exists_d K ⟨x,xV⟩
  obtain ⟨ac,u,ub,v,vb,b,bc,uv,ua,vb',ab⟩ := (law a).mp av
  apply ab
  have flow := bf u v uv
  apply Z.1.eq_of_same_members
  intro p
  constructor
  · intro pa
    have pc := i₁.transitive a ac p pa
    obtain ⟨r,rb,rp⟩ := i₁.onto p pc
    have ru := (i₁.member r rb u ub p pc a ac rp ua).mpr pa
    obtain ⟨s,sb,sv,rs⟩ := flow.2.2.1 r rb ru
    obtain ⟨q,qc,sq⟩ := gg.2.2 s sb
    have qb := (i₂.member s sb v vb q qc b bc sq vb').mp sv
    have same : p=q := Classical.byContradiction fun pq=>min p
      ((law p).mpr ⟨pc,r,rb,s,sb,q,qc,rs,rp,sq,pq⟩) pa
    exact same.symm ▸ qb
  · intro pb
    have pc := i₂.transitive b bc p pb
    obtain ⟨s,sb,sp⟩ := i₂.onto p pc
    have sv := (i₂.member s sb v vb p pc b bc sp vb').mpr pb
    obtain ⟨r,rb,ru,rs⟩ := flow.2.2.2 s sb sv
    obtain ⟨q,qc,rq⟩ := ff.2.2 r rb
    have qa := (i₁.member r rb u ub q qc a ac rq ua).mp ru
    have same : q=p := Classical.byContradiction fun qp=>min q
      ((law q).mpr ⟨qc,r,rb,s,sb,p,pc,rs,rq,sp,qp⟩) qa
    exact same ▸ qa

/- Conversely, the actual overlap relation of two literal collapses
is a genuine bounded back-and-forth; it is one actual set. -/
set_option maxHeartbeats 2500000 in
theorem vp_bisim_overlap {η P X B E C F B' E' C' F' : M.Domain}
    (prod : M.IsCartesianProduct I P η η) (pow : M.IsPowerSetOf X P)
    (s₁ : M.MemberSubset B η) (s₂ : M.MemberSubset B' η)
    (i₁ : Wc_iso_d B E C F) (i₂ : Wc_iso_d B' E' C' F') :
    ∃H,M.mem H X∧VpBackForth B E B' E' H∧
      ∀i j,Rd_entry_d i j H↔∃v,Rd_entry_d i v F∧Rd_entry_d j v F' := by
  have ff := fn0_function_l K i₁.function
  have gg := fn0_function_l K i₂.function
  obtainₛ H,rel,law := ⟪i,j∈η | ∃v,rd_entry0_sat_l(i,v,F)∧rd_entry0_sat_l(j,v,F')⟫ using I
  have hx : M.mem H X := (pow H).mpr (fun p hp=>by
    obtain ⟨i,j,ij⟩ := rel.1 p hp
    exact (prod p).mpr ⟨i,((law i j).mp ⟨p,ij,hp⟩).1,j,((law i j).mp ⟨p,ij,hp⟩).2.1,ij⟩)
  have read i j : Rd_entry_d i j H↔∃v,Rd_entry_d i v F∧Rd_entry_d j v F' := by
    refine (law i j).trans ⟨fun h=>h.2.2,?_⟩
    rintro ⟨v,iv,jv⟩
    exact ⟨s₁ i (ff.input_mem_of_pairMember iv),s₂ j (gg.input_mem_of_pairMember jv),v,iv,jv⟩
  refine ⟨H,hx,?_,read⟩
  intro i j ij
  obtain ⟨v,iv,jv⟩ := (read i j).mp ij
  have ib := ff.input_mem_of_pairMember iv
  have jb := gg.input_mem_of_pairMember jv
  have vc := ff.output_mem_of_pairMember iv
  have vc' := gg.output_mem_of_pairMember jv
  refine ⟨ib,jb,?_,?_⟩
  · intro u ub ui
    obtain ⟨t,tc,ut⟩ := ff.2.2 u ub
    have tv := (i₁.member _ ub _ ib _ tc _ vc ut iv).mp ui
    have tc' := i₂.transitive v vc' t tv
    obtain ⟨s,sb,st⟩ := i₂.onto t tc'
    exact ⟨s,sb,(i₂.member _ sb _ jb _ tc' _ vc' st jv).mpr tv,(read u s).mpr ⟨t,ut,st⟩⟩
  · intro s sb sj
    obtain ⟨t,tc',st⟩ := gg.2.2 s sb
    have tv := (i₂.member _ sb _ jb _ tc' _ vc' st jv).mp sj
    have tc := i₁.transitive v vc t tv
    obtain ⟨u,ub,ut⟩ := i₁.onto t tc
    exact ⟨u,ub,(i₁.member _ ub _ ib _ tc _ vc ut iv).mpr tv,(read u s).mpr ⟨t,ut,st⟩⟩
#print axioms vp_bisim_equal
#print axioms vp_bisim_overlap
end UltimateL.RouteCol
