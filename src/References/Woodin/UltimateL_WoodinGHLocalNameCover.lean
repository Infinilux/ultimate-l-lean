import UltimateL_WoodinGHLocalNamePack

/-! True finite-name coverage of the rudimentary closure of the seed
and the earlier Jensen levels. This completes the bounded-name chart,
not a reflection assertion for the higher Jensen layer. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLNGoodRow / ghLNGoodRow_m (w C n V F FS G i y v h r) in M
    using Z,(ZF.modelsKP Z),Z.1 :=
  ⟪∃ t ∈ w, ∃ l ∈ w, ∃ j₁ ∈ w, ∃ j₂ ∈ w, ∃ j₃ ∈ w,
    GhLNHeader(w,h,t,l,j₁,j₂,j₃) ∧ rd_entry0_sat_l(i,l,F) ∧
    ((num0_sat_l[0] (t) ∧ rd_entry0_sat_l(r,y,FS)) ∨
      ((num0_sat_l[1] (t) ∧ rd_entry0_sat_l(v,y,G)) ∨
      (j₁ ∈ n ∧ j₂ ∈ n ∧ j₃ ∈ n ∧ GhLNRankLT(F,j₁,i) ∧ GhLNRankLT(F,j₂,i) ∧ GhLNRankLT(F,j₃,i) ∧
        ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, rd_entry0_sat_l(j₁,a,V) ∧ rd_entry0_sat_l(j₂,b,V) ∧
          rd_entry0_sat_l(j₃,c,V) ∧
          (⋁ˡ k ∈ rd_menu_l, num0_sat_l[pc_tag_l k + 2] (t) ∧ rd_graph_sat_l[k] (a,b,c,y)))))⟫

private set_predicate GhLNChooseRow / ghLNChooseRow_m (w C n V F FS G i code) in M
    using Z,(ZF.modelsKP Z),Z.1 :=
  ⟪∃ y v p h r, rd_entry0_sat_l(i,y,V) ∧ kpair0_sat_l(code,v,p) ∧ kpair0_sat_l(p,h,r) ∧
    GhLNGoodRow(w,C,n,V,F,FS,G,i,y,v,h,r)⟫

variable {w R f g D C S γ FS G n V F i y : M.Domain}

include Z in
private theorem gh_ln_choose_record (real : Baire_d J w R)
    (vf : Fn0_d n C V) (ff : Fn0_d n w F) (nw : M.mem n w)
    (gen : ∀ y, M.mem y D ↔ M.mem y S ∨ ∃ a, M.mem a γ ∧ Rd_entry_d a y G)
    (seed : M.IsSetSurjectiveOnto J FS R S)
    {v₀ r₀ : M.Domain} (vγ : M.mem v₀ γ) (rR : M.mem r₀ R)
    (iy : Rd_entry_d i y V) (row : GhLNRankedRow D C n V F i y) :
    ∃ v h r, M.mem v γ ∧ M.mem h R ∧ M.mem r R ∧ GhLNGoodRow w C n V F FS G i y v h r := by
  obtain ⟨l,lw,il⟩ := ff.2.1 i (vf.bound_l iy).1
  obtain ⟨o,no⟩ := num_exists_l K 0
  have ow := num_mem_l Z.1 real.1 no
  rcases row with yd | ⟨a,an,b,bn,c,cn,la,lb,lc,u,uC,v,vC,z,zC,au,bv,cz,k,km,rd⟩
  · rcases (gen y).mp yd with ys | ⟨v,vγ,vg⟩
    · obtain ⟨r,rr,ry⟩ := seed y ys
      obtain ⟨h,hr,hdr⟩ := gh_ln_header_exists Z real ow lw ow ow ow
      exact ⟨v₀,h,r,vγ,hr,rr,o,ow,l,lw,o,ow,o,ow,o,ow,hdr,il,.inl ⟨no,ry⟩⟩
    · obtain ⟨t,nt⟩ := num_exists_l K 1
      have tw := num_mem_l Z.1 real.1 nt
      obtain ⟨h,hr,hdr⟩ := gh_ln_header_exists Z real tw lw ow ow ow
      exact ⟨v,h,r₀,vγ,hr,rR,t,tw,l,lw,o,ow,o,ow,o,ow,hdr,il,.inr (.inl ⟨nt,vg⟩)⟩
  · obtain ⟨t,nt⟩ := num_exists_l K (pc_tag_l k + 2)
    have tw := num_mem_l Z.1 real.1 nt
    have up := (real.1.isOrdinal K).transitive n nw
    obtain ⟨h,hr,hdr⟩ := gh_ln_header_exists Z real tw lw (up a an) (up b bn) (up c cn)
    exact ⟨v₀,h,r₀,vγ,hr,rR,t,tw,l,lw,a,up a an,b,up b bn,c,up c cn,hdr,il,
      .inr (.inr ⟨an,bn,cn,la,lb,lc,u,uC,v,vC,z,zC,au,bv,cz,k,km,nt,rd⟩)⟩

include Z in
set_option maxHeartbeats 2000000 in
theorem gh_ln_compile_program {A P z j : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (space : Fseq_space_d J w C A) (words : Fseq_space_d J w γ P)
    (pos : ∃ v, M.mem v γ)
    (gen : ∀ y, M.mem y D ↔ M.mem y S ∨ ∃ a, M.mem a γ ∧ Rd_entry_d a y G)
    (seed : M.IsSetSurjectiveOnto J FS R S)
    (nw : M.mem n w) (vf : Fn0_d n C V) (ff : Fn0_d n w F)
    (jz : Rd_entry_d j z V) (program : ∀ i y, Rd_entry_d i y V → GhLNRankedRow D C n V F i y) :
    ∃ p, M.mem p P ∧ ∃ r, M.mem r R ∧ GhLNRead w f g R C γ FS G A p r z := by
  obtain ⟨v₀,vγ⟩ := pos
  obtain ⟨o,empty,ow⟩ := real.1.1.1
  obtain ⟨r₀,rf₀,_⟩ := ZF.exists_constantFunction Z J (source:=w) ow
  have rR := (real.2 r₀).mpr rf₀
  have jn := (vf.bound_l jz).1
  obtain ⟨root,rootf,rootRd⟩ := ZF.exists_constantFunction Z J (source:=w)
    ((real.1.isOrdinal K).transitive n nw j jn)
  have rootR := (real.2 root).mpr rootf
  obtain ⟨Body,bp⟩ := ZF.exists_cartesianProduct Z J R R
  obtain ⟨Box,box⟩ := ZF.exists_cartesianProduct Z J γ Body
  let φ : BinarySchema 8 := ⟨closedₛ ghLNChooseRow_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest⟩
  let ρ : Env M 8 := ⟨fun i => [w,C,n,V,F,FS,G,w].get i,fun _ => w⟩
  have sat i code : φ.denote ρ i code ↔ GhLNChooseRow w C n V F FS G i code := by
    simp only [φ,schema_read,ghLNChooseRow_sat_l Z]
    rfl
  obtain ⟨Coded,cf,read⟩ := ZF.finite_uniformize_l J Z real.1 nw φ ρ (Y:=Box) (by
    intro i in'
    obtain ⟨y,_,iy⟩ := vf.2.1 i in'
    obtain ⟨v,h,r,vγ',hr,rr,packet⟩ := gh_ln_choose_record Z real vf ff nw gen seed vγ rR iy (program i y iy)
    obtain ⟨p,ph⟩ := J.total h r
    obtain ⟨code,cp⟩ := J.total v p
    exact ⟨code,(box code).mpr ⟨v,vγ',p,(bp p).mpr ⟨h,hr,r,rr,ph⟩,cp⟩,
      (sat i code).mpr ⟨y,v,p,h,r,iy,cp,ph,packet⟩⟩)
  obtain ⟨L,lf⟩ := tp_left_l J Z box
  obtain ⟨p,pf,pr⟩ := ZF.exists_compositionFunction Z J cf lf.1
  obtain ⟨J₁,bf⟩ := tp_right_l J Z box cf
  obtain ⟨L₁,lf₁⟩ := tp_left_l J Z bp
  obtain ⟨H,hf,hr⟩ := ZF.exists_compositionFunction Z J bf.1 lf₁.1
  obtain ⟨T,tf⟩ := tp_right_l J Z bp bf.1
  obtain ⟨H',hf',rootrow,hkeep⟩ := gh_ln_extend_rows Z real nw hf rootR rR
  obtain ⟨T',tf',_,tkeep⟩ := gh_ln_extend_rows Z real nw tf.1 rR rR
  obtain ⟨q,qr,qrows⟩ := gh_ln_matrix Z real idx hf'
  obtain ⟨s,sR,srows⟩ := gh_ln_matrix Z real idx tf'
  have record i y (iy : Rd_entry_d i y V) : ∃ v h r,
      M.mem v γ ∧ M.mem h R ∧ M.mem r R ∧ Rd_entry_d i v p ∧
      GhLNPayload w f g q i h ∧ GhLNPayload w f g s i r ∧ GhLNGoodRow w C n V F FS G i y v h r := by
    have in' := (vf.bound_l iy).1
    obtain ⟨code,cb,ic⟩ := cf.2.2 i in'
    obtain ⟨y',v,k,h,r,iy',ck,kr,good⟩ := (sat i code).mp (read i code ic)
    obtain rfl := (fn0_function_l K vf).1.2 _ _ _ iy iy'
    obtain ⟨v',vγ,k',kb,ck'⟩ := (box code).mp cb
    obtain ⟨rfl,rfl⟩ := J.injective ck ck'
    obtain ⟨h',hR,r',rR,kr'⟩ := (bp k).mp kb
    obtain ⟨rfl,rfl⟩ := J.injective kr kr'
    have ik := (bf.2 i k).mpr ⟨code,v,ic,ck⟩
    have ip := (pr i v).mpr ⟨in',code,ic,(lf.2 code v).mpr ⟨cb,k,ck⟩⟩
    have ih := (hr i h).mpr ⟨in',k,ik,(lf₁.2 k h).mpr ⟨kb,r,kr⟩⟩
    have ir := (tf.2 i r).mpr ⟨k,h,ik,kr⟩
    exact ⟨v,h,r,vγ,hR,rR,ip,qrows i h (hkeep i h ih),srows i r (tkeep i r ir),good⟩
  have rank i l (il : Rd_entry_d i l F) : GhLNCol 1 w f g q i l := by
    obtain ⟨y,_,iy⟩ := vf.2.1 i (ff.bound_l il).1
    obtain ⟨_,h,_,_,_,_,_,hr,_,t,_,l',_,a,_,b,_,c,_,hdr,il',_⟩ := record i y iy
    obtain rfl := (fn0_function_l K ff).1.2 _ _ _ il il'
    obtain ⟨d,dw,dn,dl⟩ := hdr.2.1
    exact ⟨d,dw,dn,(hr d dw l (ff.bound_l il).2).mp dl⟩
  have lower {a b : M.Domain} (lt : GhLNRankLT F a b) : GhLNLower w f g q a b := by
    obtain ⟨l,h,al,bh,lt⟩ := lt
    exact ⟨l,(ff.bound_l al).2,h,(ff.bound_l bh).2,rank a l al,rank b h bh,lt⟩
  have run : GhLNRun w f g R C γ FS G p q s V n := by
    refine ⟨fn0_of_function_l K pf,vf,?_⟩
    intro i _ y _ iy
    obtain ⟨v,h,r,vγ,_,rr,iv,hpack,rpack,t,tw,l,lw,a,aw,b,bw,c,cw,hdr,_,rule⟩ := record i y iy
    have tags {k : Nat} (num : Num_d k t) : GhLNTag k w f g q i := by
      obtain ⟨d,dw,d0,dt⟩ := hdr.1
      exact ⟨t,tw,num,d,dw,d0,(hpack d dw t tw).mp dt⟩
    rcases rule with ⟨n0,ry⟩ | ⟨n1,vy⟩ | ⟨an,bn,cn,la,lb,lc,x,xC,y',yC,z,zC,ax,by',cz,k,_,kt,rd⟩
    · exact .inl ⟨tags n0,r,rr,rpack,ry⟩
    · exact .inr (.inl ⟨tags n1,v,vγ,iv,vy⟩)
    · obtain ⟨d₂,dw₂,dn₂,da⟩ := hdr.2.2.1
      obtain ⟨d₃,dw₃,dn₃,db⟩ := hdr.2.2.2.1
      obtain ⟨d₄,dw₄,dn₄,dc⟩ := hdr.2.2.2.2
      exact .inr (.inr ⟨a,an,b,bn,c,cn,⟨d₂,dw₂,dn₂,(hpack d₂ dw₂ a aw).mp da⟩,
        ⟨d₃,dw₃,dn₃,(hpack d₃ dw₃ b bw).mp db⟩,⟨d₄,dw₄,dn₄,(hpack d₄ dw₄ c cw).mp dc⟩,
        lower la,lower lb,lower lc,x,xC,y',yC,z,zC,ax,by',cz,gh_ln_rud_iff.mpr ⟨k,tags kt,rd⟩⟩)
  obtain ⟨r,pack⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K ((real.2 q).mp qr))
    (fn0_of_function_l K ((real.2 s).mp sR))
  have jw := (real.1.isOrdinal K).transitive n nw j jn
  have rootCol : GhLNCol 0 w f g q n j :=
    ⟨o,ow,empty,(qrows n root rootrow o ow j jw).mp ((rootRd o j).mpr ⟨ow,rfl⟩)⟩
  exact ⟨p,(words p).mpr ⟨n,nw,pf⟩,r,(real.2 r).mpr (fn0_function_l K pack.1),
    q,qr,s,sR,pack,n,nw,V,(space V).mpr ⟨n,nw,fn0_function_l K vf⟩,run,j,jn,rootCol,jz⟩

include Z in
theorem gh_ln_cover {A P z : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (space : Fseq_space_d J w C A) (words : Fseq_space_d J w γ P)
    (pos : ∃ v, M.mem v γ) (closure : Rd_closure_d D C)
    (gen : ∀ y, M.mem y D ↔ M.mem y S ∨ ∃ a, M.mem a γ ∧ Rd_entry_d a y G)
    (seed : M.IsSetSurjectiveOnto J FS R S) (zc : M.mem z C) :
    ∃ p, M.mem p P ∧ ∃ r, M.mem r R ∧ GhLNRead w f g R C γ FS G A p r z := by
  obtain ⟨n,V,F,j,nw,vf,ff,jz,prog⟩ := gh_ln_ranked_finite_program Z real.1 closure zc
  exact gh_ln_compile_program Z real idx space words pos gen seed nw vf ff jz prog

#print axioms gh_ln_compile_program
#print axioms gh_ln_cover
end UltimateL.Intro.RankMarker
