import ColumnMathiasPoset
import YesMetaZFC.Model.Forcing.Ground.PowerGeneric
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.UBScaleSource UltimateL.Sealing
open YesMetaZFC.Model.Forcing.Internal
variable {M W : Structure.{0}} (Z : M.Models ZF) (T : W.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "L" => kp_pair_l (ZF.modelsKP T)

set_predicate BitFit / bitFit_m (A b one t) in M :=
  ⟪∀ i x, rd_entry0_sat_l(i,x,t) → (x ∈ A ↔ rd_entry0_sat_l(i,one,b))⟫

include Z T in
theorem fit_append_image (e : FullMap W M) {w X n s v x : W.Domain} {A b one : M.Domain}
    (fn : W.IsSetFunctionFromTo L s n X)
    (end' : Fseq_end_d L w v s x)
    (old : BitFit (M:=M) A b one (e.map s))
    (bit : M.mem (e.map x) A ↔ Rd_entry_d (e.map n) one b) :
    BitFit (M:=M) A b one (e.map v) := by
  have pairs : ∀ p,W.mem p v → ∃ i y,KPair_d W p i y := by
    obtain ⟨a,c,d⟩ := end'
    exact d.source.2.2.1.1
  intro i y iv
  obtain ⟨i',y',iv',rfl,rfl⟩ := (image_entries_l e.map e.full pairs i y).mp iv
  rcases (end'.entries_l L T.1 fn.2.1 i' y').mp iv' with io|⟨rfl,rfl⟩
  · exact old _ _ ((image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP T)) Z.1 i' y' s).mp io)
  · exact bit

include Z T in
theorem mathias_choose_append (e : FullMap W M) {w F X U t C s B : W.Domain} {A b one : M.Domain}
    (space : Fseq_space_d L w X F)
    (ult : Maximal_d (ℳ:=W) X U) (tree : MathiasTree T w F X U t C)
    (sc : W.mem s C) (ts : W.MemberSubset t s) (bu : W.mem B U)
    (split : ∀ V,W.mem V U → ∃ x y,W.mem x V ∧ W.mem y V ∧ M.mem (e.map x) A ∧ ¬ M.mem (e.map y) A)
    (fit : BitFit (M:=M) A b one (e.map s)) :
    ∃ v x,W.mem v C ∧ W.mem x B ∧ Fseq_end_d L w v s x ∧ BitFit (M:=M) A b one (e.map v) := by
  obtain ⟨V,vu,vr⟩ := tree.2.2.2.2 s sc ts
  obtain ⟨I,iu,ib,iv⟩ := ult.1.2.2.2 B V bu vu
  obtain ⟨n,nw,sf⟩ := (space s).mp (tree.2.2.1 s sc).1
  obtain ⟨x,y,xi,yi,xa,yna⟩ := split I iu
  by_cases bit : Rd_entry_d (e.map n) one b
  · obtain ⟨_,v,vc,_,ve⟩ := (vr x).mp (iv x xi)
    exact ⟨v,x,vc,ib x xi,ve,fit_append_image Z T e sf ve fit (iff_of_true xa bit)⟩
  · obtain ⟨_,v,vc,_,ve⟩ := (vr y).mp (iv y yi)
    exact ⟨v,y,vc,ib y yi,ve,fit_append_image Z T e sf ve fit (iff_of_false yna bit)⟩


include Z T in
theorem mathias_dense_bit_extension (e : FullMap W M) {w F X U P R D p t C : W.Domain}
    {A b one : M.Domain}
    (hw : W.IsOmega w) (space : Fseq_space_d L w X F)
    (ult : Maximal_d (ℳ:=W) X U)
    (pc : ∀ p,W.mem p P ↔ MathiasCondition T w F X U p)
    (order : ∀ p q,Rd_entry_d p q R ↔ W.mem p P ∧ W.mem q P ∧ MathiasOrder p q)
    (dense : Dense_set_d W P R P D) (pair : KPair_d W p t C) (tree : MathiasTree T w F X U t C)
    (split : ∀ V,W.mem V U → ∃ x y,W.mem x V ∧ W.mem y V ∧ M.mem (e.map x) A ∧ ¬ M.mem (e.map y) A)
    (fit : BitFit (M:=M) A b one (e.map t)) :
    ∃ q d v V s x,W.mem q P ∧ W.mem d D ∧ Rd_entry_d q p R ∧ Rd_entry_d q d R ∧
      KPair_d W q v V ∧ MathiasTree T w F X U v V ∧
      W.MemberSubset t s ∧ Fseq_end_d L w v s x ∧ BitFit (M:=M) A b one (e.map v) := by
  obtain ⟨E,B,Q,H,r,rank,er,br,all⟩ := mathias_dense_rank_all T hw space ult pc order dense
  let Ct := e.map C
  let tt := e.map t
  let HH := e.map H
  let rr := e.map r
  obtainₛ S,readS := ⟪s ∈ Ct | tt ⊆ s ∧ BitFit(A,b,one,s)⟫
  obtainₛ Y,readY := ⟪a ∈ HH | ∃ s ∈ S,rd_entry0_sat_l(s,a,rr)⟫
  have ent (s a : W.Domain) : Rd_entry_d s a r ↔ Rd_entry_d (e.map s) (e.map a) rr :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP T)) Z.1 s a r
  have sourceS : M.mem tt S := (readS tt).mpr ⟨e.mem.mpr tree.2.1,fun _ h=>h,fit⟩
  obtain ⟨a,aH,ta⟩ := rank.rank.2.2 t (all t tree.1)
  obtain ⟨i,iy,imin⟩ := KP.mem_minimal_exists_d K ⟨e.map a,(readY (e.map a)).mpr ⟨e.mem.mpr aH,tt,sourceS,(ent t a).mp ta⟩⟩
  obtain ⟨iH,s,sS,si⟩ := (readY i).mp iy
  obtain ⟨sc,tss,sfit⟩ := (readS s).mp sS
  obtain ⟨s0,sc0,es⟩ := (e.full C s).mp sc
  subst s
  obtain ⟨i,iH,rfl⟩ := (e.full H i).mp iH
  have ts : W.MemberSubset t s0 := fun x xt=>e.mem.mp (tss (e.map x) (e.mem.mpr xt))
  have si' := (ent s0 i).mpr si
  have sf := (tree.2.2.1 s0 sc0).1
  have sb : W.mem s0 B := by
    apply Classical.byContradiction
    intro ns
    obtain ⟨J',ju,jr⟩ := rank.inside s0 (all s0 sf) ns
    obtain ⟨v,x,vc,xj,ve,vfit⟩ := mathias_choose_append Z T e space ult tree sc0 ts ju split sfit
    have vf := (tree.2.2.1 v vc).1
    have xx := ult.1.1 J' ju x xj
    obtain ⟨vq,lt⟩ := jr x v xj vf ((er s0 x v).mpr ⟨sf,xx,vf,ve⟩)
    obtain ⟨j,jH,vj⟩ := rank.rank.2.2 v vq
    have ji := lt i j si' vj
    have vS := (readS (e.map v)).mpr ⟨e.mem.mpr vc,fun z zt=>by
      obtain ⟨z0,zt0,rfl⟩ := (e.full t z).mp zt
      exact e.mem.mpr (ve.subset_l L z0 (ts z0 zt0)),vfit⟩
    exact imin (e.map j) ((readY (e.map j)).mpr ⟨e.mem.mpr jH,e.map v,vS,(ent v j).mp vj⟩) (e.mem.mpr ji)
  obtain ⟨_,d,dD,T',dp,dt⟩ := (br s0).mp sb
  obtain ⟨V,Vtree,VC,VT⟩ := mathias_intersection T ult tree dt ts sc0
  obtain ⟨v,x,vc,xx,ve,vfit⟩ := mathias_choose_append Z T e space ult Vtree Vtree.2.1 (fun _ h=>h) ult.1.2.1 split sfit
  obtain ⟨V',V'tree,V'V⟩ := mathias_reroot T hw space Vtree (ve.subset_l L) vc
  obtain ⟨q,qp⟩ := L.total v V'
  have pp := (pc p).mpr ⟨t,C,pair,tree⟩
  have dp' := (pc d).mpr ⟨s0,T',dp,dt⟩
  have qP := (pc q).mpr ⟨v,V',qp,V'tree⟩
  exact ⟨q,d,v,V',s0,x,qP,dD,
    (order q p).mpr ⟨qP,pp,v,V',t,C,qp,pair,fun z zt=>ve.subset_l L z (ts z zt),fun z zv=>VC z (V'V z zv)⟩,
    (order q d).mpr ⟨qP,dp',v,V',s0,T',qp,dp,ve.subset_l L,fun z zv=>VT z (V'V z zv)⟩,
    qp,V'tree,ts,ve,vfit⟩


set_predicate BitCondition / bitCondition_m (A b one p) in M :=
  ⟪∃ t C,kpair0_sat_l(p,t,C) ∧ BitFit(A,b,one,t)⟫

set_predicate BitDenseStep / bitDenseStep_m (R D p q) in M :=
  ⟪rd_entry0_sat_l(q,p,R) ∧ ∃ d ∈ D,rd_entry0_sat_l(q,d,R)⟫

include Z T in
theorem mathias_bit_generic (e : FullMap W M) {w F X U P R 𝒟 p t C : W.Domain}
    {w' A b one fD : M.Domain}
    (hw : W.IsOmega w) (hw' : M.IsOmega w') (dc : Dc_d J w')
    (space : Fseq_space_d L w X F) (ult : Maximal_d (ℳ:=W) X U)
    (O : Cond_order_d W P R P)
    (pc : ∀ p,W.mem p P ↔ MathiasCondition T w F X U p)
    (order : ∀ p q,Rd_entry_d p q R ↔ W.mem p P ∧ W.mem q P ∧ MathiasOrder p q)
    (family : ∀ D,W.mem D 𝒟 ↔ Dense_set_d W P R P D)
    (enum : M.IsSetFunctionFromTo J fD w' (e.map 𝒟)) (onto : M.IsSetSurjectiveOnto J fD w' (e.map 𝒟))
    (pair : KPair_d W p t C) (tree : MathiasTree T w F X U t C)
    (split : ∀ V,W.mem V U → ∃ x y,W.mem x V ∧ W.mem y V ∧ M.mem (e.map x) A ∧ ¬ M.mem (e.map y) A)
    (fit : BitFit (M:=M) A b one (e.map t)) :
    ∃ H,M.MemberSubset H (e.map P) ∧ M.mem (e.map p) H ∧
      Generic_d W P R P (fun q=>M.mem (e.map q) H) ∧
      ∀ q t C,M.mem (e.map q) H → KPair_d W q t C → BitFit (M:=M) A b one (e.map t) := by
  let P0 := e.map P
  let R0 := e.map R
  obtainₛ Q,qr := ⟪u ∈ P0 | BitCondition(A,b,one,u)⟫
  have qp : M.mem (e.map p) Q := (qr (e.map p)).mpr
    ⟨e.mem.mpr ((pc p).mpr ⟨t,C,pair,tree⟩),e.map t,e.map C,image_kpair_l e.map e.full pair,fit⟩
  let ρ : Env M 1 := ⟨fun _=>R0,fun _=>R0⟩
  let φ : UnarySchema 3 := ⟨closedₛ bitDenseStep_m (.bound 3) (.bound 1) (.bound 2) .newest⟩
  have sat p D q : φ.denote ((ρ.push p).push D) q ↔ BitDenseStep (M:=M) R0 D p q := by
    exact bitDenseStep_sat_l Z.1 (((ρ.push p).push D).push q) (.bound 3) (.bound 1) (.bound 2) .newest
  have ent (p q : W.Domain) : Rd_entry_d p q R ↔ Rd_entry_d (e.map p) (e.map q) R0 :=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP T)) Z.1 p q R
  have total u D (uQ : M.mem u Q) (dD : M.mem D (e.map 𝒟)) :
      ∃ v,M.mem v Q ∧ φ.denote ((ρ.push u).push D) v := by
    obtain ⟨uP,t',C',upair,ufit⟩ := (qr u).mp uQ
    obtain ⟨u0,uP0,eu⟩ := (e.full P u).mp uP
    subst u
    obtain ⟨t,C,pair,tree⟩ := (pc u0).mp uP0
    obtain ⟨et,ec⟩ := kpair_injective_l M (image_kpair_l e.map e.full pair) upair
    obtain ⟨D0,dd,rfl⟩ := (e.full 𝒟 D).mp dD
    obtain ⟨v,d,t0,C0,s,x,vP,dD,vp,vd,pair',tree',ts,ve,fit'⟩ :=
      mathias_dense_bit_extension Z T e hw space ult pc order ((family D0).mp dd) pair tree split (et.symm ▸ ufit)
    exact ⟨e.map v,(qr (e.map v)).mpr ⟨e.mem.mpr vP,e.map t0,e.map C0,image_kpair_l e.map e.full pair',fit'⟩,
      (sat (e.map u0) (e.map D0) (e.map v)).mpr ⟨(ent v u0).mp vp,e.map d,e.mem.mpr dD,(ent v d).mp vd⟩⟩
  obtain ⟨f,ff,zero,step⟩ := dc.parameter_l J Z hw' φ ρ enum qp total
  have ff' : M.IsSetFunctionFromTo J f w' P0 :=
    ⟨ff.1,ff.2.1,fun i iw=>by obtain ⟨v,vq,iv⟩ := ff.2.2 i iw; exact ⟨v,((qr v).mp vq).1,iv⟩⟩
  have om := image_cond_order_l (ZF.modelsKP T) Z.1 e.map e.inj e.full O
  obtain ⟨Dnil,empty,_⟩ := hw'.1.1
  obtain ⟨H,hr,filter,merge⟩ := sequence_filter_l Z om hw' ff'
    (D:=Dnil) (fun i j u v succ iu jv=>by
      obtain ⟨D,dD,iD⟩ := enum.2.2 i (ff.input_mem_of_pairMember iu)
      exact ((sat u D v).mp (step i j u v succ iu jv D iD)).1)
    (fun E eD=>(empty E eD).elim)
  have allD : ∀ D,M.mem D (e.map 𝒟) → ∃ q,M.mem q H ∧ M.mem q D := by
    intro D dD
    obtain ⟨i,iw,iD⟩ := onto D dD
    obtain ⟨j,succ,jw⟩ := hw'.1.2 i iw
    obtain ⟨u,uq,iu⟩ := ff.2.2 i iw
    obtain ⟨v,vq,jv⟩ := ff.2.2 j jw
    obtain ⟨vu,d,dd,vd⟩ := (sat u D v).mp (step i j u v succ iu jv D iD)
    have dP : M.mem d P0 := by
      obtain ⟨D0,d0,rfl⟩ := (e.full 𝒟 D).mp dD
      obtain ⟨d0',dd0,rfl⟩ := (e.full D0 d).mp dd
      exact e.mem.mpr (((family D0).mp d0).1 d0' dd0).1
    exact ⟨d,(hr d).mpr ⟨dP,j,v,jv,vd⟩,dd⟩
  have filt : Gset_d P0 R0 P0 (e.map 𝒟) H :=
    ⟨filter.proper,filter.inhabited,filter.upward,filter.directed,fun _ _ D dD _=>allD D dD⟩
  have initial : M.mem (e.map p) H := by
    obtain ⟨i,empty',iw⟩ := hw'.1.1
    exact (hr _).mpr ⟨((qr _).mp qp).1,i,e.map p,zero i empty',om.refl _ ((qr _).mp qp).1⟩
  refine ⟨H,fun u uh=>(filter.proper u uh).1,initial,
    filt.ground_global_l T Z.1 e.map e.inj e.full O (fun D dD=>(family D).mpr dD),?_⟩
  intro q t C qH pair
  obtain ⟨qP,i,v,iv,vq⟩ := (hr (e.map q)).mp qH
  obtain ⟨vP,s,S,vpair,vfit⟩ := (qr v).mp (ff.output_mem_of_pairMember iv)
  obtain ⟨v0,vP0,rfl⟩ := (e.full P v).mp vP
  obtain ⟨_,_,s0,S0,t0,C0,vpair',qpair',ts,sc⟩ := (order v0 q).mp ((ent v0 q).mpr vq)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l W pair qpair'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M (image_kpair_l e.map e.full vpair') vpair
  intro i' x' ix
  obtain ⟨p,pair',pt⟩ := ix
  obtain ⟨p0,pt0,rfl⟩ := (e.full t p).mp pt
  exact vfit i' x' ⟨e.map p0,pair',e.mem.mpr (ts p0 pt0)⟩

#print axioms mathias_bit_generic
#print axioms mathias_dense_bit_extension
#print axioms fit_append_image
#print axioms mathias_choose_append
end UltimateL.RouteCol
