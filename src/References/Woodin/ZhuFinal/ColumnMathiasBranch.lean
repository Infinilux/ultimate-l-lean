import ColumnMathiasBitGeneric
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem mathias_extend_one {w F X U P R p t C : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q R ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    (pair : KPair_d M p t C) (tree : MathiasTree Z w F X U t C) :
    ∃ q v V x,M.mem q P ∧ Rd_entry_d q p R ∧ KPair_d M q v V ∧
      MathiasTree Z w F X U v V ∧ Fseq_end_d J w v t x := by
  obtain ⟨A,au,ar⟩ := tree.2.2.2.2 t tree.2.1 (fun _ h=>h)
  obtain ⟨x,xa⟩ := ult.2.1 A au
  obtain ⟨xx,v,vc,vf,ve⟩ := (ar x).mp xa
  obtain ⟨V,Vtree,VC⟩ := mathias_reroot Z hw space tree (ve.subset_l J) vc
  obtain ⟨q,qp⟩ := J.total v V
  have qP := (pc q).mpr ⟨v,V,qp,Vtree⟩
  have pP := (pc p).mpr ⟨t,C,pair,tree⟩
  exact ⟨q,v,V,x,qP,(order q p).mpr ⟨qP,pP,v,V,t,C,qp,pair,ve.subset_l J,VC⟩,qp,Vtree,ve⟩

set_predicate HasTrunkDigit / hasTrunkDigit_m (p i) in M :=
  ⟪∃ t C,kpair0_sat_l(p,t,C) ∧ ∃ x,rd_entry0_sat_l(i,x,t)⟫

include Z in
theorem mathias_digit_dense {w F X U P R i : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F) (ult : Maximal_d (ℳ:=M) X U)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q R ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    (O : Cond_order_d M P R P) (iw : M.mem i w) :
    ∃ D,Dense_set_d M P R P D ∧ ∀ p,M.mem p D ↔ M.mem p P ∧ HasTrunkDigit p i := by
  have total (p : M.Domain) (pp : M.mem p P) :
      ∀ i,M.mem i w → ∃ q,M.mem q P ∧ Rd_entry_d q p R ∧ HasTrunkDigit q i := by
    apply hw.induction
    · obtainₛ Y,yr := ⟪i ∈ w | ∃ q ∈ P,rd_entry0_sat_l(q,p,R) ∧ HasTrunkDigit(q,i)⟫
      exact ⟨Y,yr⟩
    · intro o oe
      obtain ⟨t,C,pt,tree⟩ := (pc p).mp pp
      obtain ⟨n,nw,tf⟩ := (space t).mp tree.1
      by_cases on : M.mem o n
      · obtain ⟨x,_,ox⟩ := tf.2.2 o on
        exact ⟨p,pp,O.refl p pp,t,C,pt,x,ox⟩
      · have eq : n=o := by
          obtain ⟨o0,oe0,ow0⟩ := hw.1.1
          have eo := Z.1.eq_of_same_members o0 o (fun z=>⟨fun zo=>(oe0 z zo).elim,fun zo=>(oe z zo).elim⟩)
          have oo := (hw.isOrdinal K).mem (eo ▸ ow0)
          rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem nw) oo with eq|no|on'
          · exact eq
          · exact (oe n no).elim
          · exact (on on').elim
        obtain ⟨q,v,V,x,qP,qp,qv,Vtree,ve⟩ := mathias_extend_one Z hw space ult pc order pt tree
        exact ⟨q,qP,qp,v,V,qv,x,(ve.entries_l J Z.1 tf.2.1 o x).mpr (.inr ⟨eq.symm,rfl⟩)⟩
    · intro j jw ⟨q,qP,qp,t,C,qt,x,jx⟩ k succ
      obtain ⟨t',C',qt',tree⟩ := (pc q).mp qP
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M qt qt'
      obtain ⟨n,nw,tf⟩ := (space t).mp tree.1
      have jn := tf.input_mem_of_pairMember jx
      by_cases kn : M.mem k n
      · obtain ⟨z,_,kz⟩ := tf.2.2 k kn
        exact ⟨q,qP,qp,t,C,qt,z,kz⟩
      · have kw : M.mem k w := by
          obtain ⟨u,us,uw⟩ := hw.1.2 j jw
          exact (Z.1.eq_of_same_members u k (fun x=>(us x).trans (succ x).symm)) ▸ uw
        have eq : n=k := by
          rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem nw) ((hw.isOrdinal K).mem kw) with eq|nk|kn'
          · exact eq
          · rcases (succ n).mp nk with nj|nj
            · exact (KP.mem_irrefl_d K n ((hw.isOrdinal K).mem nw |>.transitive j jn n nj)).elim
            · exact (KP.mem_irrefl_d K n ((Z.1.eq_of_same_members n j nj).symm ▸ jn)).elim
          · exact (kn kn').elim
        obtain ⟨r,v,V,x,rP,rq,rv,Vtree,ve⟩ := mathias_extend_one Z hw space ult pc order qt tree
        exact ⟨r,rP,O.trans r q p rP qP pp rq qp,v,V,rv,x,
          (ve.entries_l J Z.1 tf.2.1 k x).mpr (.inr ⟨eq.symm,rfl⟩)⟩
  obtainₛ D,dr := ⟪p ∈ P | HasTrunkDigit(p,i)⟫
  refine ⟨D,⟨fun p pd=>⟨((dr p).mp pd).1,fun eq=>KP.mem_irrefl_d K P (eq ▸ ((dr p).mp pd).1)⟩,?_⟩,dr⟩
  intro p pp ne
  obtain ⟨q,qP,qp,qi⟩ := total p pp i iw
  exact ⟨q,⟨qP,fun eq=>KP.mem_irrefl_d K P (eq ▸ qP),qp⟩,(dr q).mpr ⟨qP,qi⟩⟩

set_predicate AcceptedDigit / acceptedDigit_m (H i x) in M :=
  ⟪∃ p ∈ H,∃ t C,kpair0_sat_l(p,t,C) ∧ rd_entry0_sat_l(i,x,t)⟫

set_predicate TreeFits / treeFits_m (F h t C) in M :=
  ⟪t ⊆ h ∧ ∀ s ∈ F,s ⊆ h → s ∈ C⟫

variable {W : Structure.{0}} (T : W.Models ZF)
local_alias "L" => kp_pair_l (ZF.modelsKP T)

include Z T in
theorem mathias_generic_branch (e : FullMap W M) {w F X U P R : W.Domain}
    {H A b one : M.Domain}
    (hw : W.IsOmega w) (space : Fseq_space_d L w X F)
    (ult : Maximal_d (ℳ:=W) X U)
    (pc : ∀ p,W.mem p P ↔ MathiasCondition T w F X U p)
    (order : ∀ p q,Rd_entry_d p q R ↔ W.mem p P ∧ W.mem q P ∧ MathiasOrder p q)
    (O : Cond_order_d W P R P)
    (sub : M.MemberSubset H (e.map P))
    (gen : Generic_d W P R P (fun q=>M.mem (e.map q) H))
    (fit : ∀ q t C,M.mem (e.map q) H → KPair_d W q t C → BitFit (M:=M) A b one (e.map t)) :
    ∃ h,M.IsSetFunctionFromTo J h (e.map w) (e.map X) ∧ BitFit (M:=M) A b one h ∧
      ∀ p t C,KPair_d W p t C → MathiasTree T w F X U t C →
        (M.mem (e.map p) H ↔ TreeFits (M:=M) (e.map F) h (e.map t) (e.map C)) := by
  let w0 := e.map w
  let X0 := e.map X
  have hw0 : M.IsOmega w0 := image_omega_kp_l e.map e.inj e.full T K hw
  have ref {s t : W.Domain} (st : W.MemberSubset s t) : M.MemberSubset (e.map s) (e.map t) := by
    intro x xs
    obtain ⟨y,ys,rfl⟩ := (e.full s x).mp xs
    exact e.mem.mpr (st y ys)
  have down {s t : W.Domain} (st : M.MemberSubset (e.map s) (e.map t)) : W.MemberSubset s t :=
    fun x xs=>e.mem.mp (st (e.map x) (e.mem.mpr xs))
  have ent (i x t : W.Domain) : Rd_entry_d i x t ↔ Rd_entry_d (e.map i) (e.map x) (e.map t) :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP T)) Z.1 i x t
  have digit i (iw : W.mem i w) : ∃ p t C x,M.mem (e.map p) H ∧ KPair_d W p t C ∧
      MathiasTree T w F X U t C ∧ W.mem x X ∧ Rd_entry_d i x t := by
    obtain ⟨D,dense,dr⟩ := mathias_digit_dense T hw space ult pc order O iw
    obtain ⟨p,ph⟩ := gen.inhabited
    obtain ⟨q,qh,qd⟩ := gen.meets p ph D (fun r rr=>dense.2 r rr.1 rr.2.1)
    obtain ⟨qP,t,C,qt,x,ix⟩ := (dr q).mp qd
    obtain ⟨s,V,qs,tree⟩ := (pc q).mp qP
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W qt qs
    obtain ⟨n,nw,tf⟩ := (space t).mp tree.1
    exact ⟨q,t,C,x,qh,qt,tree,tf.output_mem_of_pairMember ix,ix⟩
  have accepted {p t C : M.Domain} (ph : M.mem p H) (pt : KPair_d M p t C) :
      ∃ q s V,M.mem (e.map q) H ∧ KPair_d W q s V ∧ MathiasTree T w F X U s V ∧
        e.map s=t ∧ e.map V=C := by
    obtain ⟨q,qP,eq⟩ := (e.full P p).mp (sub p ph)
    obtain ⟨s,V,qs,tree⟩ := (pc q).mp qP
    have tt := kpair_injective_l M (eq ▸ image_kpair_l e.map e.full qs) pt
    exact ⟨q,s,V,eq.symm ▸ ph,qs,tree,tt.1,tt.2⟩
  have unique i x y (a : AcceptedDigit (M:=M) H i x) (b : AcceptedDigit (M:=M) H i y) : x=y := by
    obtain ⟨p,ph,t,C,pt,ix⟩ := a
    obtain ⟨q,qh,s,V,qs,iy⟩ := b
    obtain ⟨p0,t0,C0,ph0,pt0,tree0,et,ec⟩ := accepted ph pt
    obtain ⟨q0,s0,V0,qh0,qs0,tree1,es,ev⟩ := accepted qh qs
    obtain ⟨r,rh,rp,rq⟩ := gen.directed p0 q0 ph0 qh0
    obtain ⟨u,K',ru,tr⟩ := (pc r).mp (gen.proper r rh).1
    obtain ⟨_,_,u',K'',t',C',ru',pt',tu,ku⟩ := (order r p0).mp rp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W ru ru'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W pt0 pt'
    obtain ⟨_,_,u',K'',s',V',ru',qs',su,kv⟩ := (order r q0).mp rq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W ru ru'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W qs0 qs'
    obtain ⟨n,nw,uf⟩ := (space u).mp tr.1
    have f := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full uf
    obtain ⟨p1,pp1,p1t⟩ := ix
    obtain ⟨p2,pp2,p2s⟩ := iy
    exact f.1.2 i x y ⟨p1,pp1,ref tu p1 (et.symm ▸ p1t)⟩ ⟨p2,pp2,ref su p2 (es.symm ▸ p2s)⟩
  obtainₛ (point) h,hf,hr := ⟪i ∈ w0 ↦ x ∈ X0 | x ∈ X0 ∧ AcceptedDigit(H,i,x)⟫ using J
  case total =>
    intro i iw
    obtain ⟨j,jw,rfl⟩ := (e.full w i).mp iw
    obtain ⟨p,t,C,x,ph,pt,tree,xx,jx⟩ := digit j jw
    exact ⟨e.map x,e.mem.mpr xx,e.map p,ph,e.map t,e.map C,image_kpair_l e.map e.full pt,(ent j x t).mp jx⟩
  refine ⟨h,hf,?_,?_⟩
  · intro i x ix
    obtain ⟨_,_,p,ph,t,C,pt,ix'⟩ := (hr i x).mp ix
    obtain ⟨q,s,V,qh,qs,tree,es,ev⟩ := accepted ph pt
    exact fit q s V qh qs i x (es.symm ▸ ix')
  have trunk_sub {p t C : W.Domain} (ph : M.mem (e.map p) H) (pair : KPair_d W p t C)
      (tree : MathiasTree T w F X U t C) : M.MemberSubset (e.map t) h := by
    intro a at'
    obtain ⟨s,st,rfl⟩ := (e.full t a).mp at'
    obtain ⟨n,nw,tf⟩ := (space t).mp tree.1
    obtain ⟨i,x,six⟩ := tf.1.1 s st
    have ix : Rd_entry_d i x t := ⟨s,six,st⟩
    have ih := (ent i x t).mp ix
    obtain ⟨u,pu,uh⟩ := (hr (e.map i) (e.map x)).mpr
      ⟨e.mem.mpr ((hw.isOrdinal (ZF.modelsKP T)).transitive n nw i (tf.input_mem_of_pairMember ix)),
       e.mem.mpr (tf.output_mem_of_pairMember ix),e.map p,ph,e.map t,e.map C,image_kpair_l e.map e.full pair,ih⟩
    exact kpair_unique_l M Z.1 pu (image_kpair_l e.map e.full six) ▸ uh
  have fimg := image_fseq_l T Z e.map e.inj e.full hw hw0 space
  have treefit {p t C : W.Domain} (ph : M.mem (e.map p) H) (pair : KPair_d W p t C)
      (tree : MathiasTree T w F X U t C) : TreeFits (M:=M) (e.map F) h (e.map t) (e.map C) := by
    refine ⟨trunk_sub ph pair tree,?_⟩
    intro s sF sh
    obtain ⟨s0,sF0,rfl⟩ := (e.full F s).mp sF
    obtain ⟨n,nw,sf⟩ := (space s0).mp sF0
    obtain ⟨q,u,V,x,qh,qu,ut,xx,nx⟩ := digit n nw
    have uh := trunk_sub qh qu ut
    obtain ⟨m,mw,uf⟩ := (space u).mp ut.1
    have im := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full sf
    have jm := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full uf
    have su : W.MemberSubset s0 u := by
      rcases ds_prefix_compare_l J Z.1 (hw0.isOrdinal K) (e.mem.mpr nw) (e.mem.mpr mw) im jm hf.1 sh uh with su|us
      · exact down su
      · obtain ⟨a,ap,au⟩ := nx
        exact (KP.mem_irrefl_d (ZF.modelsKP T) n (sf.input_mem_of_pairMember ⟨a,ap,down us a au⟩)).elim
    obtain ⟨r,rh,rp,rq⟩ := gen.directed p q ph qh
    obtain ⟨v,W',rv,vt⟩ := (pc r).mp (gen.proper r rh).1
    obtain ⟨_,_,v',W'',t',C',rv',pt',tv,wc⟩ := (order r p).mp rp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W rv rv'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W pair pt'
    obtain ⟨_,_,v',W'',u',V',rv',qu',uv,wv⟩ := (order r q).mp rq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W rv rv'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W qu qu'
    exact e.mem.mpr (tree.2.2.2.1 v (wc v vt.2.1) s0 sF0 (fun z zs=>uv z (su z zs)))
  intro p t C pair tree
  refine ⟨fun ph=>treefit ph pair tree,?_⟩
  intro tf
  have pp := (pc p).mpr ⟨t,C,pair,tree⟩
  apply (Generic_d.mem_iff_compatible_l T O gen pp).mpr
  intro q qh
  obtain ⟨s,V,qs,st⟩ := (pc q).mp (gen.proper q qh).1
  have sf := treefit qh qs st
  obtain ⟨n,nw,fn⟩ := (space t).mp tree.1
  obtain ⟨m,mw,fm⟩ := (space s).mp st.1
  have im := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full fn
  have jm := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full fm
  rcases ds_prefix_compare_l J Z.1 (hw0.isOrdinal K) (e.mem.mpr nw) (e.mem.mpr mw) im jm hf.1 tf.1 sf.1 with ts|st'
  · obtain ⟨K',tr,kc,kv⟩ := mathias_intersection T ult tree st (down ts) (e.mem.mp (tf.2 (e.map s) (e.mem.mpr st.1) sf.1))
    obtain ⟨r,rp⟩ := L.total s K'
    have rP := (pc r).mpr ⟨s,K',rp,tr⟩
    exact ⟨r,⟨rP,fun eq=>KP.mem_irrefl_d (ZF.modelsKP T) P (eq ▸ rP),
      (order r q).mpr ⟨rP,(gen.proper q qh).1,s,K',s,V,rp,qs,fun _ h=>h,kv⟩⟩,
      (order r p).mpr ⟨rP,pp,s,K',t,C,rp,pair,down ts,kc⟩⟩
  · obtain ⟨K',tr,kv,kc⟩ := mathias_intersection T ult st tree (down st') (e.mem.mp (sf.2 (e.map t) (e.mem.mpr tree.1) tf.1))
    obtain ⟨r,rp⟩ := L.total t K'
    have rP := (pc r).mpr ⟨t,K',rp,tr⟩
    exact ⟨r,⟨rP,fun eq=>KP.mem_irrefl_d (ZF.modelsKP T) P (eq ▸ rP),
      (order r q).mpr ⟨rP,(gen.proper q qh).1,t,K',s,V,rp,qs,down st',kv⟩⟩,
      (order r p).mpr ⟨rP,pp,t,K',t,C,rp,pair,fun _ h=>h,kc⟩⟩

#print axioms mathias_generic_branch
#print axioms mathias_extend_one
#print axioms mathias_digit_dense
end UltimateL.RouteCol
