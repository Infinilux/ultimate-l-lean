import UltimateL_WoodinGHSlidingActual
import UltimateL_WoodinGHSlidingTest
import UltimateL_WoodinGHSlidingReadyCollapse
import UltimateL_WoodinGHSlidingLocalTape
import UltimateL_WoodinGHSlidingDecodeCodes
import UltimateL_WoodinGHSlidingJensenEnclosure
import UltimateL_WoodinGHSlidingNativeEnclosure

/-! The genuine directed countable construction with bounded old
degrees gives a new successful marked graph in the original carrier.
The original decoder is transported via the same ordinal code and
actual rank and assignment certificates, not replaced by another test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge UltimateL.Sealing.Reduction

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
variable {U S β A w R f g x : M.Domain}

private theorem sliding_cover_restrict {H : M.Domain} {Φ Ψ : Lr_family}
    (cover : GhSlidingQueryCover S β U H Φ) (h : ∀ p ∈ Ψ, p ∈ Φ) :
    GhSlidingQueryCover S β U H Ψ := by
  intro l lH a ab
  obtain ⟨d,C,T,db,ad,jC,tU,tH,lT,tc,st,sc,close⟩ := cover l lH a ab
  exact ⟨d,C,T,db,ad,jC,tU,tH,lT,tc,st,sc,fun q hq => close q (h q hq)⟩

private noncomputable def slidingFixedFamily : Lr_family :=
  ghSlidingReadyQueries ++ (ghSlidingJensenEnclosureQueries ++ (ghSlidingCodeQueries ++
    (ghSlidingRankQueries ++ (ghSlidingFnQueries ++ ghSlidingFixedQueries))))

include Z in
set_option maxHeartbeats 1850000 in
theorem gh_sliding_fixed_collapse
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (xr : M.mem x R)
    (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R) (up : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (native : GhNativeRootDecoder (M:=M) U x decode)
    (cf : M.IsCofinality J w β) :
    ∃ H Q T L, M.MemberSubset R H ∧ GhSlideNames Z w R U H Q ∧ M.TransitiveSet T ∧
      Mc_iso_d H T L ∧ (∀ y, M.mem y R → Rd_entry_d y y L) ∧
      ∃ st : M.mem S T, GhReadyAt (M := M) S T st ∧ GhNativeRootDecoder (M := M) T x decode := by
  have trS := seed.transitive
  have trU := ja_transitive_l S K₁ trS up.2
  obtain ⟨lim,ord⟩ := gh_native_jensen_ready_height Z up trU su ready
  have wβ := gh_native_ready_above_omega Z real seed up trU su ready
  have wU := ((ord w).mp wβ).1
  have rud := plain_jensen_limit_rud Z lim up
  obtain ⟨q,hit⟩ := (gh_fixed_hit_exists Z trU rud real.1 wU).mp native
  obtain ⟨α,z,p,t,X,e,a,s,_,xU,xUrank,eU,aU,sU,pt,pq,rank,empty,ex,codeSyntax,seq,E,assign,pos,unique⟩ :=
    (gh_root_tape_read Z trU rud real.1 wU).mp hit
  obtain ⟨B,G,bU,gU,rankMatrix⟩ := rank
  obtain ⟨c,rel₀,n,F,G',m,Form,k,Truth,Val,cu,ru,nu,fu,g'u,mu,foru,ku,tru,vu,sm,nx,nw,sf,fi,upd,form,eval,ky,gy⟩ := pos
  let dparams := [w,X,e,a,s,x,E,α,z,t,p,q,c,rel₀,n,F,G',m,Form,k,Truth,Val]
  have allU : ∀ y ∈ dparams, M.mem y U := by
    simp only [dparams,List.forall_mem_cons]
    exact ⟨wU,xUrank,eU,aU,sU,xU,assign.1,pt.1,pt.2.1,pq.1,pq.2.1,pq.2.2.1,
      cu,ru,nu,fu,g'u,mu,foru,ku,tru,vu,by simp⟩
  have keep := gh_carry_and Z lim.1 (gh_carry_finite Z lim up dparams allU) <|
    gh_carry_and Z lim.1 (gh_carry_pair Z lim up pt) <|
    gh_carry_and Z lim.1 (gh_carry_pair Z lim up pq) <|
    gh_carry_and Z lim.1 (gh_carry_syntax Z lim up real.1 codeSyntax) (gh_carry_sequence Z lim up real.1 seq)
  obtain ⟨i,iβ,W,jW,keepD⟩ := keep
  have wSetU := ja_mem_l S K₁ iβ jW.2 up.2
  have trW := ja_transitive_l S K₁ trS jW.2
  obtain ⟨D,Q,Jf,C0,dU,qU,jfU,c0U,jD,cert,wQ,wD⟩ :=
    gh_sliding_native_enclosure Z trU su ready wSetU wU (real.1.isOrdinal K)
  have trD := ja_transitive_l W K₁ trW jD.2
  have rudD := plain_jensen_limit_rud Z (real.1.isLimitOrdinal K) jD
  obtain ⟨allD,ptD,pqD,syntaxD,seqD⟩ := keepD D (ja_seed_l W K₁ jD.2)
  simp only [dparams,List.forall_mem_cons] at allD
  obtain ⟨wd,xd,eD,aD,sD,xD,eDset,αD,zD,tD,pD,qD,cd,rld,nd,fd,g'd,md,ford,kd,trd,vd,_⟩ := allD
  have posD : GhFixedLocal Z D w X e a s x E :=
    ⟨c,rel₀,n,F,G',m,Form,k,Truth,Val,cd,rld,nd,fd,g'd,md,ford,kd,trd,vd,sm,nx,nw,sf,fi,upd,form,eval,ky,gy⟩
  let exposed := [W,D,Q,Jf,C0,w,X,e,a,s,x,E,α,z,t,p,q,B,G]
  have params : ∀ y ∈ exposed, M.mem y U := by
    simp only [exposed,List.forall_mem_cons]
    exact ⟨wSetU,dU,qU,jfU,c0U,wU,xUrank,eU,aU,sU,xU,assign.1,pt.1,pt.2.1,pq.1,pq.2.1,
      pq.2.2.1,bU,gU,by simp⟩
  obtain ⟨H,Run,sub,sH,all,occ,names,cover⟩ :=
    gh_sliding_actual Z real idx dc seed ar up su ready cf slidingFixedFamily exposed params
  have hReady := sliding_cover_restrict cover (Ψ := ghSlidingReadyQueries) (fun p pp => List.mem_append_left _ pp)
  have hEncl := sliding_cover_restrict cover (Ψ := ghSlidingJensenEnclosureQueries)
    (fun p pp => List.mem_append_right _ (List.mem_append_left _ pp))
  have hCodes := sliding_cover_restrict cover (Ψ := ghSlidingCodeQueries)
    (fun p pp => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ pp)))
  have hRank := sliding_cover_restrict cover (Ψ := ghSlidingRankQueries)
    (fun p pp => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ pp))))
  have hAssign := sliding_cover_restrict cover (Ψ := ghSlidingFnQueries)
    (fun p pp => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ pp)))))
  have hLocal := sliding_cover_restrict cover (Ψ := ghSlidingFixedQueries)
    (fun p pp => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ pp)))))
  obtain ⟨T,L,tt,iso,fixed,_,wId,sT,readyT,rudT⟩ := gh_sliding_ready_collapse Z real seed lim up su ready
    sub sH all (occ _ (by simp [exposed])) hReady
  have image v (hv : v ∈ exposed) := iso.function.2.1 v (occ v hv)
  obtain ⟨W',_,wm⟩ := image W (by simp [exposed])
  obtain ⟨D',_,dm⟩ := image D (by simp [exposed])
  obtain ⟨Q',_,qm⟩ := image Q (by simp [exposed])
  obtain ⟨Jf',_,jfm⟩ := image Jf (by simp [exposed])
  obtain ⟨C0',_,c0m⟩ := image C0 (by simp [exposed])
  obtain ⟨X',_,Xm⟩ := image X (by simp [exposed])
  obtain ⟨e',et,em⟩ := image e (by simp [exposed])
  obtain ⟨a',at',am⟩ := image a (by simp [exposed])
  obtain ⟨s',st',sm'⟩ := image s (by simp [exposed])
  obtain ⟨E',_,Em⟩ := image E (by simp [exposed])
  obtain ⟨α',_,αm⟩ := image α (by simp [exposed])
  obtain ⟨z',_,zm⟩ := image z (by simp [exposed])
  obtain ⟨t',_,tm⟩ := image t (by simp [exposed])
  obtain ⟨p',_,pm⟩ := image p (by simp [exposed])
  obtain ⟨q',_,q'm⟩ := image q (by simp [exposed])
  obtain ⟨B',_,Bm⟩ := image B (by simp [exposed])
  obtain ⟨G'',_,Gm⟩ := image G (by simp [exposed])
  have rs : M.mem R S := by
    obtain ⟨r,pr,_,ps,_⟩ := seed
    exact trS r ps R ((pr R).mpr (.inr rfl))
  have fix y (yr : M.mem y R) := fixed y (trS R rs y yr)
  have xId := fix x xr
  obtain ⟨_,_,trD',rudD'⟩ := gh_sliding_jensen_enclosure_collapse Z lim trS up su sub sH hEncl iso tt sT
    wm wId dm qm jfm c0m trW cert wQ wD real.1
  obtain ⟨pt',pq',codeSyntax',seq'⟩ := gh_sliding_codes_collapse Z lim trS up su sub sH hCodes iso tt sT dm wId
    αm zm tm pm q'm am sm' trD rudD trD' rudD' wd αD zD tD pD qD aD sD ptD pqD syntaxD seqD
  have rank' := gh_sliding_rank_collapse Z lim trS up su sub sH hRank iso tt sT αm Xm Bm Gm rankMatrix
  have assign' := gh_sliding_assignments_collapse Z lim trS up su sub sH hAssign iso tt sT wId Xm Em assign
  have locals := gh_sliding_local_tape_collapse Z lim trS up su sub sH hLocal iso tt sT
    trD rudD dU trD' rudD' wd xd eD aD sD xD eDset dm wId Xm em am sm' xId Em posD unique assign'
  have eEmpty y (ye : M.mem y e') : False := by
    obtain ⟨u,_,uy⟩ := (iso.bijection_l K).2 y (tt e' et y ye)
    exact empty u ((iso.member u e y e' uy em).mpr ye)
  have ex' := (iso.member e X e' X' em Xm).mp ex
  have wt := (iso.function.bound_l wId).2
  have xt := (iso.function.bound_l xId).2
  have tape : GhRootTape Z T w q' x :=
    ⟨α',z',p',t',X',e',a',s',wt,xt,(iso.function.bound_l Xm).2,et,at',st',
      pt',pq',rank',eEmpty,ex',codeSyntax',seq',locals⟩
  have dec := (gh_fixed_hit_exists Z tt rudT real.1 wt).mpr
    ⟨q',(gh_root_tape_read Z tt rudT real.1 wt).mpr tape⟩
  exact ⟨H,Run,T,L,(fun y yr => all y (trS R rs y yr)),names,tt,iso,fix,sT,readyT,dec⟩

include Z in
theorem gh_sliding_fixed_root
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (xr : M.mem x R)
    (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R) (up : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (native : GhNativeRootDecoder (M:=M) U x decode)
    (cf : M.IsCofinality J w β) (bound : GhSlideBound Z w R U) :
    ∃ E, M.mem E U ∧ M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R := by
  obtain ⟨_,_,_,_,all,names,tt,iso,fix,st,good,dec⟩ :=
    gh_sliding_fixed_collapse Z real idx dc xr seed ar up su ready native cf
  exact gh_sliding_test Z real idx dc xr seed ar up su ready all names bound tt iso fix st good dec

#print axioms gh_sliding_fixed_collapse
#print axioms gh_sliding_fixed_root
end UltimateL.Intro.RankMarker
