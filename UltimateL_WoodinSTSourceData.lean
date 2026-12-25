import UltimateL_WoodinSTNormalData

/-! From one native rectangle to its uniquely specified rooted
normalized source, read in L[P] for its own bounded parameter P.
No real of the ambient target is used as a choice parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w S R e z a b c d U E A B r P Y δ : M.Domain}

structure GhSTFour (w a b c d : M.Domain) : Prop where
  aw : M.mem a w
  bw : M.mem b w
  cw : M.mem c w
  dw : M.mem d w
  tags : GhLarsonDistinctTags (M:=M) a b c d

include Z in
theorem gh_st_four (hw : M.IsOmega w) : ∃ a b c d, GhSTFour (M:=M) w a b c d := by
  obtain ⟨a,_,aw⟩ := hw.1.1
  obtain ⟨b,ab,bw⟩ := hw.1.2 a aw
  obtain ⟨c,bc,cw⟩ := hw.1.2 b bw
  obtain ⟨d,cd,dw⟩ := hw.1.2 c cw
  have wo := hw.isOrdinal K
  have ac := (wo.mem cw).transitive b bc.predecessor_mem a ab.predecessor_mem
  have bd := (wo.mem dw).transitive c cd.predecessor_mem b bc.predecessor_mem
  have ad := (wo.mem dw).transitive c cd.predecessor_mem a ac
  have ne {i j} (h : M.mem i j) : i≠j := fun p => KP.mem_irrefl_d K i (p.symm ▸ h)
  exact ⟨a,b,c,d,aw,bw,cw,dw,ne ab.predecessor_mem,ne ac,ne ad,ne bc.predecessor_mem,ne bd,
    ne cd.predecessor_mem⟩

set_option maxHeartbeats 3000000 in
set_predicate GhSTSource / ghSTSource_m (w R S z a b c d e P Y U E A B r) in M using Z, Z.1, J :=
  ⟪GhSTPacket(w,z,e,P) ∧ (∀ x, x ∈ Y ↔ x ∈ R ∧ GhSTSpot(e,x,z)) ∧
    ∃ T H L F Q i, GhSTRowPack(e,T,H,L,F,Q) ∧ GhSTNorm(w,S,T,H,L,F,a,b,c,d,U,E,A,B) ∧
      rd_entry0_sat_l(w,i,Q) ∧ oc_pair_sat_l(a,i,r)⟫

theorem gh_st_source_unique {P' Y' U' E' A' B' r' : M.Domain}
    (native : GhSTNativeRow Z w δ S z e)
    (h : GhSTSource Z w R S z a b c d e P Y U E A B r)
    (g : GhSTSource Z w R S z a b c d e P' Y' U' E' A' B' r') :
    P=P' ∧ Y=Y' ∧ U=U' ∧ E=E' ∧ A=A' ∧ B=B' ∧ r=r' := by
  obtain ⟨T,H,L,F,Q,_,_,k,row,_⟩ := native
  obtain ⟨p,y,_,_,_,_,_,i,s,n,wi,ir⟩ := h
  obtain ⟨p',y',_,_,_,_,_,j,s',n',wj,jr⟩ := g
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_unpack Z k s
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_unpack Z k s'
  obtain rfl := row.single w i j wi wj
  obtain ⟨rfl,rfl,rfl,rfl⟩ := gh_st_norm_unique Z n n'
  exact ⟨gh_st_packet_unique Z p p',Z.1.eq_of_same_members _ _ (fun x => (y x).trans (y' x).symm),
    rfl,rfl,rfl,rfl,oc_pair_unique_l J Z ir jr⟩

set_option maxHeartbeats 2600000 in
theorem gh_st_source_exists (real : Baire_d J w R)
    (hz : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (inf : M.IsInfiniteCardinal J w δ) (wd : M.mem w δ)
    (words : Fseq_space_d J w w S) (four : GhSTFour (M:=M) w a b c d)
    (native : GhSTNativeRow Z w δ S z e) :
    ∃ P Y U E A B r τ ν A₀, GhSTSource Z w R S z a b c d e P Y U E A B r ∧
      M.mem τ δ ∧ M.MemberSubset P τ ∧ Seed (M:=M) P P A₀ ∧
      GhLarsonBooleanSource Z w R Y ν S U E A B r ∧
      La_d A₀ S ∧ La_d A₀ U ∧ La_d A₀ E ∧ La_d A₀ A ∧ La_d A₀ B ∧ La_d A₀ r := by
  obtain ⟨T,H,L,F,Q,td,wt,k,row,eq⟩ := native
  have ot := inf.1.1.mem td
  have hw := real.1
  obtain ⟨P,τ,pack,bd,sub,packet⟩ := gh_st_packet_exists Z hw hz zw inf wd words td k row
  obtain ⟨A₀,base⟩ := seed_exists Z P P
  obtain ⟨word,_,hh,ll,ff,_⟩ :=
    gh_boolean_packet_fields_in_seed Z hw hz words ot base (base.contains_left Z) packet
  obtain ⟨U,E,A,B,norm,ui,ei,ai,bi⟩ := gh_st_norm_in_seed Z hw base ot words
    ⟨hh,ll,ff⟩ four.aw four.bw four.cw four.dw
  have graph : GhLarsonNormGraph Z w S T H L F a b c d U E A B :=
    ⟨norm.1,norm.2.1,norm.2.2.1,norm.2.2.2.1,norm.2.2.2.2.1⟩
  have all p (pu : M.mem p U) : M.IsOrdinal p := by
    rcases (graph.nodes p).mp pu with ⟨_,_,h|h|h⟩|⟨_,_,_,_,h⟩
    all_goals exact (oc_pair_types_l J Z h).2.2
  obtain ⟨ν,on,un⟩ := gh_field_bound Z all
  have ow := hw.isOrdinal K
  have self : M.MemberSubset T T := fun _ => id
  have cyl := gh_larson_norm_cylinder Z graph four.tags hw ot self (ow.mem four.bw) row.graph.wf
  obtain ⟨i,it,wi,root⟩ := gh_larson_direct_row_root Z row wt
  obtain ⟨r,ir⟩ := oc_pair_exists_l J Z (ow.mem four.aw) (ot.mem it)
  have ru := (graph.nodes r).mpr (.inl ⟨i,it,.inl ir⟩)
  have lab : ∀ t s, M.mem t T → Rd_entry_d t s F → M.mem s S := by
    rintro t s _ ⟨p,pr,pf⟩
    obtain ⟨u,_,v,vs,uv⟩ := row.graph.labels p pf
    obtain ⟨rfl,rfl⟩ := J.injective pr uv
    exact vs
  obtainₛ Y,cut := ⟪x ∈ R | GhSTSpot(e,x,z)⟫ using J
  refine ⟨P,Y,U,E,A,B,r,τ,ν,A₀,⟨pack,cut,T,H,L,F,Q,i,k,norm,wi,ir⟩,bd,sub,base,
    ⟨on,un,words,cyl,ru,?_⟩,word,ui,ei,ai,bi,la_ordinal_l A₀ (ZF.models_kpi_l Z)
      base.transitive (all _ ru)⟩
  intro x xr
  obtain ⟨V,ev,only⟩ := bsem_exists_unique_l J Z row.graph.wf L F x
  obtain ⟨V',ev',only'⟩ := bsem_exists_unique_l J Z cyl.wf A B x
  have law := gh_larson_normal_truth Z graph four.tags hw words ot self
    (ow.mem four.aw) (ow.mem four.bw) (ow.mem four.cw) (ow.mem four.dw) row.graph.wf lab ev ev' i it r ir
  refine (cut x).trans ((and_iff_right xr).trans ((eq x).symm.trans ((root x).trans ?_)))
  constructor
  · rintro ⟨D,ed,id'⟩
    exact ⟨V',ev',law.mpr ((only D ed).symm ▸ id')⟩
  rintro ⟨D,ed,rd⟩
  exact ⟨V,ev,law.mp ((only' D ed).symm ▸ rd)⟩

#print axioms gh_st_source_exists
#print axioms gh_st_source_unique
end UltimateL.Intro.RankMarker
