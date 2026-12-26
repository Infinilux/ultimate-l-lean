import ColumnZhuPrefixRun

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5200000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

set_predicate ZhuRunHit / zhu_run_hit_m (w T F R p) in M satisfies zhu_run_hit_read :=
  ⟪∃ i∈w,∃ s∈T,rd_entry0_sat_l(i,s,F)∧∃ n K,kpair0_sat_l(s,n,K)∧
    ∃ q∈K,rd_entry0_sat_l(q,p,R)⟫

/-- Actual full upward closure of the internally cofinal sequence.
It meets every genuine global dense set of the old captured hull.
All bounded filters are actually born and each evaluated natural
relation is a literal bounded old name of one such filter. -/
structure ZhuCommonH
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (P0 R0 ninit Hinit : M.Domain) where
  run : ZhuPrefixRun CM S P0 R0 ninit Hinit
  H : M.Domain
  read : ∀ p,M.mem p H↔M.mem p P0∧ZhuRunHit w run.states run.F R0 p
  proper : M.MemberSubset H P0
  inhabited : ∃ p,M.mem p H
  upward : ∀ p q,M.mem p H→M.mem q P0→Rd_entry_d p q R0→M.mem q H
  directed : ∀ p q,M.mem p H→M.mem q H→∃ r,M.mem r H∧Rd_entry_d r p R0∧Rd_entry_d r q R0
  global : ∀ D,M.mem D S.W0→M.MemberSubset D P0→ZhuGlobalDense P0 R0 D→∃ p,M.mem p H∧M.mem p D
  contains : ∀ i t n K,Rd_entry_d i t run.F→KPair_d M t n K→M.MemberSubset K H
  cofinal : ∀ n,M.mem n w→∃ i t l K,Rd_entry_d i t run.F∧KPair_d M t l K∧M.mem n l
  captures : ∀ y,M.mem y S.U→ZhuNatRelation w y→
    ∃ i t l K P R b P' R' V τ,Rd_entry_d i t run.F∧KPair_d M t l K∧M.mem l w∧
      Fp_stage_d Z w η l P R b∧Rd_entry_d P P' S.F0∧Rd_entry_d R R' S.F0∧
      Gset_d P' R' P' S.W0 K∧ZhuLowBorn CM w η S.X S.W0 S.F0 K∧
      M.mem V S.W0∧M.mem τ V∧Supp_d M P' V∧Nv_value_d K V τ y∧
      ZhuOldLowSupport CM w η S.W0 S.F0 V

theorem zhu_common_H_of_run
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {P R P0 R0 ninit Hinit : M.Domain}
    (prod : Fp_product_d Z w η P R) (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (T : ZhuPrefixRun CM S P0 R0 ninit Hinit) :
    Nonempty (ZhuCommonH CM S P0 R0 ninit Hinit) := by
  let F := T.F
  let B := T.states
  obtainₛ H,hr := ⟪p∈P0 | ZhuRunHit(w,B,F,R0,p)⟫
  have read p : M.mem p H↔M.mem p P0∧ZhuRunHit w T.states T.F R0 p := hr p
  have sub : M.MemberSubset H P0 := fun p hp=>((read p).mp hp).1
  have row i s (is : Rd_entry_d i s T.F) := (T.state s).mp (T.f.output_mem_of_pairMember is)
  have getrow i s n K (is : Rd_entry_d i s T.F) (sp : KPair_d M s n K) :
      ZhuPrefixRow CM w η S.X S.W0 S.F0 n K := by
    obtain ⟨n',K',sq,r⟩ := row i s is
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M sp sq
    exact r
  have refl p (hp : M.mem p P0) : Rd_entry_d p p R0 :=
    (zhu_collapsed_prefix_order CM S hw prod pe re hp hp).mpr (Fp_le_d.refl_l I p)
  have trans p q r (hp : M.mem p P0) (hq : M.mem q P0) (hr' : M.mem r P0)
      (pq : Rd_entry_d p q R0) (qr : Rd_entry_d q r R0) : Rd_entry_d p r R0 :=
    (zhu_collapsed_prefix_order CM S hw prod pe re hp hr').mpr
      (((zhu_collapsed_prefix_order CM S hw prod pe re hp hq).mp pq).trans_l I
       ((zhu_collapsed_prefix_order CM S hw prod pe re hq hr').mp qr))
  have ksub i s n K (is : Rd_entry_d i s T.F) (sp : KPair_d M s n K) : M.MemberSubset K P0 := by
    obtain ⟨nw,born,Cn,Rn,b,C0,Rn0,old,ce,cr,gen⟩ := getrow i s n K is sp
    exact fun p pK=>zhu_collapsed_prefix_subset CM S prod nw old pe ce p (gen.proper p pK).1
  have contains i s n K (is : Rd_entry_d i s T.F) (sp : KPair_d M s n K) : M.MemberSubset K H := by
    intro p pK
    have pP := ksub i s n K is sp p pK
    exact (read p).mpr ⟨pP,i,T.f.input_mem_of_pairMember is,s,T.f.output_mem_of_pairMember is,is,n,K,sp,p,pK,refl p pP⟩
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨s0,s0F,s0p⟩ := T.initial o empty
  obtain ⟨nw,born,Cn,Rn,b,C0,Rn0,old,ce,cr,gen⟩ := getrow o s0 ninit Hinit s0F s0p
  obtain ⟨p,pK⟩ := gen.inhabited
  have inhabited : ∃ p,M.mem p H := ⟨p,contains o s0 ninit Hinit s0F s0p p pK⟩
  have upward p q (pH : M.mem p H) (qP : M.mem q P0) (pq : Rd_entry_d p q R0) : M.mem q H := by
    obtain ⟨pP,i,iw,s,sT,is,n,K,sp,r,rK,rp⟩ := (read p).mp pH
    exact (read q).mpr ⟨qP,i,iw,s,sT,is,n,K,sp,r,rK,trans r p q (ksub i s n K is sp r rK) pP qP rp pq⟩
  have directed p q (pH : M.mem p H) (qH : M.mem q H) :
      ∃ r,M.mem r H∧Rd_entry_d r p R0∧Rd_entry_d r q R0 := by
    obtain ⟨pP,i,iw,s,sT,is,n,K,sp,a,aK,ap⟩ := (read p).mp pH
    obtain ⟨qP,j,jw,t,tT,jt,l,J,tp,b,bJ,bq⟩ := (read q).mp qH
    obtain ⟨k,kw,ik,jk⟩ := zhu_natural_bound CM hw iw jw
    obtain ⟨r,rs,rw⟩ := hw.1.2 k kw
    have ir : M.mem i r := by
      rcases (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare i iw k kw with eq|lt|gt
      · exact (Z.1.eq_of_same_members _ _ eq).symm ▸ rs.predecessor_mem
      · exact (rs i).mpr (.inl lt)
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) k (ik k gt)).elim
    have jr : M.mem j r := by
      rcases (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare j jw k kw with eq|lt|gt
      · exact (Z.1.eq_of_same_members _ _ eq).symm ▸ rs.predecessor_mem
      · exact (rs j).mpr (.inl lt)
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) k (jk k gt)).elim
    obtain ⟨u,_,ru⟩ := T.f.2.2 r rw
    obtain ⟨n',K',l',L',sp',up,nl,fwd1⟩ := T.chain i r s u ir is ru
    obtain ⟨nEq,KEq⟩ := kpair_injective_l M sp sp'
    subst n' K'
    obtain ⟨m',J',h',G',tp',up',lh,fwd2⟩ := T.chain j r t u jr jt ru
    obtain ⟨lEq,JEq⟩ := kpair_injective_l M tp tp'
    subst m' J'
    obtain ⟨hEq,GEq⟩ := kpair_injective_l M up up'
    subst h' G'
    obtain ⟨a',aL,aa⟩ := fwd1 a aK
    obtain ⟨b',bL,bb⟩ := fwd2 b bJ
    obtain ⟨lw',_,Cl,Rl,bl,Cl0,Rl0,lold,le,lr,lgen⟩ := getrow r u l' L' ru up
    obtain ⟨d,dL,da,db⟩ := lgen.directed a' b' aL bL
    have dP := ksub r u l' L' ru up d dL
    have aP := ksub i s n K is sp a aK
    have bP := ksub j t l J jt tp b bJ
    have a'P := ksub r u l' L' ru up a' aL
    have b'P := ksub r u l' L' ru up b' bL
    have loc p q (pL : M.mem p L') (qL : M.mem q L') (pq : Rd_entry_d p q Rl0) :
        Rd_entry_d p q R0 := (zhu_collapsed_prefix_order CM S hw prod pe re
        (ksub r u l' L' ru up p pL) (ksub r u l' L' ru up q qL)).mpr
      ((zhu_collapsed_prefix_local_order CM S hw lold le lr (lgen.proper p pL).1 (lgen.proper q qL).1).mp pq)
    exact ⟨d,contains r u l' L' ru up d dL,
      trans d a' p dP a'P pP (loc d a' dL aL da) (trans a' a p a'P aP pP aa ap),
      trans d b' q dP b'P qP (loc d b' dL bL db) (trans b' b q b'P bP qP bb bq)⟩
  have challenge a (ha : M.mem a T.challenges) :
      ∃ i j s t,Rd_entry_d i s T.F∧Rd_entry_d j t T.F∧ZhuPrefixChallenge CM w η S.X S.W0 S.F0 S.U P0 R0 s a t := by
    obtain ⟨i,iw,ia⟩ := T.onto a ha
    obtain ⟨j,succ,jw⟩ := hw.1.2 i iw
    obtain ⟨s,_,is⟩ := T.f.2.2 i iw
    obtain ⟨t,_,jt⟩ := T.f.2.2 j jw
    exact ⟨i,j,s,t,is,jt,T.step i j s t a succ is jt ia⟩
  have global D (dw : M.mem D S.W0) (dsub : M.MemberSubset D P0) (dense : ZhuGlobalDense P0 R0 D) :
      ∃ p,M.mem p H∧M.mem p D := by
    obtain ⟨i,j,s,t,is,jt,_,l,K,tp,_,test,_⟩ := challenge D ((T.tests D).mpr (.inl dw))
    obtain ⟨d,dd,p,pK,pd⟩ := test ⟨dw,dsub,dense⟩
    exact ⟨d,upward p d (contains j t l K jt tp p pK) (dsub d dd) pd,dd⟩
  have cofinal n (nw : M.mem n w) :
      ∃ i t l K,Rd_entry_d i t T.F∧KPair_d M t l K∧M.mem n l := by
    obtain ⟨i,j,s,t,is,jt,_,l,K,tp,test,_,_⟩ := challenge n ((T.tests n).mpr (.inr (.inr nw)))
    exact ⟨j,t,l,K,jt,tp,test nw⟩
  have captures y (hy : M.mem y S.U) (yr : ZhuNatRelation w y) :
      ∃ i t l K P R b P' R' V τ,Rd_entry_d i t T.F∧KPair_d M t l K∧M.mem l w∧
        Fp_stage_d Z w η l P R b∧Rd_entry_d P P' S.F0∧Rd_entry_d R R' S.F0∧
        Gset_d P' R' P' S.W0 K∧ZhuLowBorn CM w η S.X S.W0 S.F0 K∧
        M.mem V S.W0∧M.mem τ V∧Supp_d M P' V∧Nv_value_d K V τ y∧
        ZhuOldLowSupport CM w η S.W0 S.F0 V := by
    obtain ⟨i,j,s,t,is,jt,_,l,K,tp,_,_,real⟩ := challenge y ((T.tests y).mpr (.inr (.inl hy)))
    obtain ⟨Cl,Rl,bl,Cl0,V,τ,lo,le,vW,τV,supp,val,low⟩ := real ⟨hy,yr⟩
    obtain ⟨lw,born,Cn,Rn,b,C0,Rn0,old,ce,cr,gen⟩ := getrow j t l K jt tp
    obtain ⟨cEq,rEq,bEq⟩ := lo.unique_l Z old
    have c0eq := S.F0iso.function.2.2 Cn (S.F0iso.function.bound_l ce).1 Cl0
      (S.F0iso.function.bound_l le).2 C0 (S.F0iso.function.bound_l ce).2 (cEq ▸ le) ce
    exact ⟨j,t,l,K,Cn,Rn,b,C0,Rn0,V,τ,jt,tp,lw,old,ce,cr,gen,born,vW,τV,c0eq ▸ supp,val,low⟩
  exact ⟨{
    run := T
    H := H
    read := read
    proper := sub
    inhabited := inhabited
    upward := upward
    directed := directed
    global := global
    contains := contains
    cofinal := cofinal
    captures := captures }⟩

#print axioms zhu_common_H_of_run
end UltimateL.RouteCol
