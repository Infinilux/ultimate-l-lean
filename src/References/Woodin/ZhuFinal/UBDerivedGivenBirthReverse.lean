import UBDerivedOriginalPairCover
import UBDerivedProbePairTruth
import UBDerivedBirthUnionOldBranch
import UBDerivedBirthSignRead
import AvgSignedRowSCS
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteCol.AvgTree
variable {M W X:Structure.{0}} (ZM:M.Models ZF)(CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
local_alias "J"=>kp_pair_l (ZF.modelsKP ZM)
variable {P L: M.Domain} {G:M.Domain→Prop}
local_alias "N"=>extension_l M ZM P L P G
variable {ww lam Kp Pw Lw:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "Gw"=> (fun p=>X.mem (j.map p) f)
local_alias "Ew"=>extension_l W Z Pw Lw Pw (fun p=>X.mem (j.map p) f)
variable (eW:FullMap W Ew)
set_option maxHeartbeats 10000000

include ZM CW ZX in
theorem vp_given_birth_reverse
    (countM:∃d:Nat→M.Domain,Function.Surjective d)(countW:∃d:Nat→W.Domain,Function.Surjective d)
    {w R S D U F b x0:M.Domain}
    (real:Baire_d J w R)(ad:AD_d J)(dc:Dc_d J w)
    (ordS:∀a,M.mem a S→M.IsOrdinal a)(degrees:RelDegreeSpace R S D)(martin:RelMartin R S D U)
    (space:Fseq_space_d J w D F)(ult:Maximal_d (ℳ:=M) D U)(cc:FilterZF.Cc_d w D U)
    (O:Cond_order_d M P L P)(bp:M.mem b P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (pc:∀p,M.mem p P↔MathiasCondition ZM w F D U p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (gen:Generic_d M P L P G)(bg:G b)
    (m:FullMap M N)(ground:∀a,Gval_d M P L P G a (m.map a))
    (allOrd:∀y,N.IsOrdinal y→∃a,M.IsOrdinal a∧m.map a=y)
    {g:N.Domain}(gf:N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (preserves_zf_l O ZM gen))) g (m.map w) (m.map D))
    (fits:∀p t C,KPair_d M p t C→MathiasTree ZM w F D U t C→
      (G p↔TreeFits (M:=N) (m.map F) g (m.map t) (m.map C)))
    (xR:M.mem x0 R)
    (i:FullMap W N)(k:FullMap N X)(wk:∀a,k.map (i.map a)=j.map a)
    (high:Levy Z ww lam Kp Pw Lw)(genW:Generic_d W Pw Lw Pw Gw)
    (eg:∀a,Gval_d W Pw Lw Pw Gw a (eW.map a))
    (r:FullMap Ew X)(rg:∀a y,Gval_d W Pw Lw Pw Gw a y→r.map y=j.map a)
    (bounded:∀x,X.mem x (k.map (m.map R))↔VpNativeBoundedReal Z j ww lam f x)
    (hw:W.IsOmega ww)(inf:W.IsInfiniteCardinal I ww lam)
    (cof:∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem ww κ∧
      W.IsRegularCardinal I κ∧W.IsStrongLimitCardinal I κ)
    {AB:X.Domain}(sub:X.MemberSubset AB (k.map (m.map R)))
    (hom:VpSymmetricHomWitness CW (w:=ww) (lam:=lam) j eW AB (k.map (m.map R)) r):
    ∃B₀ Ω₀ Q FW T₀ S₁,k.map (m.map B₀)=AB∧M.MemberSubset B₀ R∧M.IsOrdinal Ω₀∧
      GroundPair ZM w R B₀ Ω₀ Q FW T₀ S₁:=by
  let ZN:=preserves_zf_l O ZM gen
  let KN:=ZF.modelsKP ZN
  have ol:=inf.1.1
  obtain ⟨birth,κ,Yw,Fw,oκ,py,pf,T,S0,tt,ts,comp,spos,sneg⟩:=hom
  let Wb:=birth.model
  let CB:=birth.zfc
  let ZB:=ZFC.models_zf_l CB
  let KB:=ZF.modelsKP ZB
  let IB:=kp_pair_l KB
  let wb:=birth.j.map ww
  let lb:=birth.j.map lam
  have wbO:=image_omega_kp_l birth.j.map birth.j.inj birth.j.full Z KB hw
  have lbO:Wb.IsOrdinal lb:=(KP.kp_ord_image_l (ZF.modelsKP Z) KB birth.j.map birth.j.inj birth.j.full).mp ol
  obtain ⟨Rb,B,bpair⟩:=vp_birth_ground_signs CW ZX j eW hw ol high genW eg r rg bounded birth py pf tt ts spos sneg
  obtain ⟨infB,cofB⟩:=vp_birth_cofinal_cardinals CW eW hw inf cof birth
  have cnt := countW
  obtain ⟨e₀,eonto⟩:=cnt
  have countB:∃d:Nat→Wb.Domain,Function.Surjective d:=extension_countable_l Z e₀ eonto
  obtain ⟨H₀,Hb,hc₀,hEq,hRead,u,ur,us⟩:=vp_bounded_stage_inner_map CW ZX ZM ZN j eW hw ol cof high genW eg r rg m k i wk real bounded birth
  obtain ⟨I₀,H,tab,read⟩:=vp_fixed_bounded_probe_table CB countB bpair infB cofB comp
  obtain ⟨X0,G0,A,Γ,Y0,F0,d,HT,HS,Tp,Tn,data⟩:=vp_probe_union_source CB wbO lbO tab read
  obtain ⟨Γw,gpw⟩:=ZF.exists_cartesianProduct Z I lam lam
  obtain ⟨Ygw,ypw⟩:=ZF.exists_cartesianProduct Z I ww Γw
  obtain ⟨Fgw,fpw⟩:=ZF.fseq_space_exists_l I Z hw Ygw
  have gpB:=image_product_l (hEN:=ZB.1) (hPN:=KP.exists_pair KB) birth.j.map birth.j.inj birth.j.full gpw
  have Γe:birth.j.map Γw=Γ:=ZB.1.eq_of_same_members _ _ fun x=>(gpB x).trans (data.tags x).symm
  have ypB:=image_product_l (hEN:=ZB.1) (hPN:=KP.exists_pair KB) birth.j.map birth.j.inj birth.j.full ypw
  have Ye:birth.j.map Ygw=Y0:=ZB.1.eq_of_same_members _ _ fun x=>(ypB x).trans (Γe.symm ▸ (data.alphabet x).symm)
  have fpB:=image_fseq_l Z ZB birth.j.map birth.j.inj birth.j.full hw wbO fpw
  have Fe:birth.j.map Fgw=F0:=ZB.1.eq_of_same_members _ _ fun x=>(fpB x).trans (Ye.symm ▸ (data.words x).symm)
  have cover x xr:=vp_birth_union_old_branch CW ZX ZM ZN j eW countW hw ol cof high genW eg r rg m k i wk
     real bounded birth u ur us cofB tab read data Ye Fe (x:=x) xr
  obtain ⟨lam0,Γ0,Y1,F1,ol0,gp0,yp0,fs0,lame,ye,fe,B',truth⟩:=
    vp_probe_union_pair_in_model ZM CB ZN m u allOrd real wbO lbO data (by
      intro x xr
      obtain ⟨a,_,_,hc,af,ab,ax⟩:=cover x xr
      exact ⟨a,m.mem.mpr xr,hc,af,ab,ax⟩)
  obtain ⟨τT,τS,τB,p0,nt,ns,nb,p0g,p0P,tv,sv,bv,law⟩:=
    vp_pair_name_condition ZM O bp top gen bg m ground truth
  obtain ⟨t0,C0,pair0,tree0⟩:=(pc p0).mp p0P
  obtain ⟨B₀,Ω₀,Q,FW,T₀,S₁,be,bsub,oΩ0,scs⟩:=
    vp_pure_sign_stabilization ZM countM real ad dc space fs0 ordS degrees martin ol0 gp0 yp0 ult cc O bp top
      pair0 tree0 nt ns nb pc order law xR gen bg p0g m ground bv gf fits
  let v := birth.i.composed r
  let uX := u.composed k
  have wN:=image_omega_kp_l u.map u.inj u.full ZB KN wbO
  have wN':=image_omega_kp_l m.map m.inj m.full ZM KN real.1
  have we:u.map wb=m.map w:=wN.eq_l ZN.1 wN'
  have uAlign a:uX.map (birth.j.map a)=j.map a:=(congrArg k.map (ur a)).trans (wk a)
  have wX:=image_omega_kp_l uX.map uX.inj uX.full ZB (ZF.modelsKP ZX) wbO
  have disPosNeg:=tp_disjoint_image_l ZB ZX uX.map uX.inj uX.full wbO wX (ZFC.dc_l IB CB wbO)
    bpair.2.1 data.alphabet bpair.2.2.1 data.words tt data.negTree (by
      intro x px nx
      obtain ⟨a,af,ab,ax⟩:=px
      have xr:=fn0_of_function_l KB ax.1
      exact data.negative x xr nx ((bpair.2.2.2.2.2 x xr).1.mp ⟨a,af,ab,ax⟩))
  have disNewPos:=tp_disjoint_image_l ZB ZX uX.map uX.inj uX.full wbO wX (ZFC.dc_l IB CB wbO)
    data.alphabet bpair.2.1 data.words bpair.2.2.1 data.posTree ts (by
      intro x px nx
      obtain ⟨a,af,ab,ax⟩:=px
      have xr:=fn0_of_function_l KB ax.1
      exact ((bpair.2.2.2.2.2 x xr).2.mp nx) (data.positive x xr ⟨a,af,ab,ax⟩))
  have eqBits x (xr:M.mem x R): M.mem x B₀↔X.mem (k.map (m.map x)) AB := by
    have xX:X.mem (k.map (m.map x)) (k.map (m.map R)):=k.mem.mpr (m.mem.mpr xr)
    have oldSign {V:Wb.Domain}(tree:Tree_d (birth.j.map Fw) V)
        (src:∃ y:Ew.Domain,r.map y=k.map (m.map x)∧StageProjectionUnion birth (birth.j.map Yw) (birth.j.map Fw) V y):
        Tp_projection_d (kp_pair_l (ZF.modelsKP ZX)) (uX.map wb) (uX.map wb) (uX.map (birth.j.map Yw)) (uX.map (birth.j.map Fw)) (uX.map V) (k.map (m.map x)):=by
      obtain ⟨y,yx,hit⟩:=src
      have hx:=vp_birth_stage_projection_image CW ZX j eW hw high genW eg r rg birth py pf tree hit
      rw [←uAlign ww,←uAlign Yw,←uAlign Fw,←us Fw V tree.1,yx] at hx
      exact hx
    have up:=image_product_l (hEN:=ZN.1) (hPN:=KP.exists_pair KN) u.map u.inj u.full data.alphabet
    have moveNew {V:Wb.Domain}(br:Tp_projection_d (kp_pair_l KN) (m.map w) (m.map w) (m.map Y1) (m.map F1) (u.map V) (m.map x)):
        Tp_projection_d (kp_pair_l (ZF.modelsKP ZX)) (uX.map wb) (uX.map wb) (uX.map Y0) (uX.map F0) (uX.map V) (k.map (m.map x)):=by
      have p':Tp_projection_d (kp_pair_l KN) (u.map wb) (u.map wb) (u.map Y0) (u.map F0) (u.map V) (m.map x):=by
        rw [we,←ye,←fe]; exact br
      exact Tp_projection_d.image_l ZN ZX k.map k.inj k.full up p'
    obtain ⟨pos,neg,_⟩:=truth.2.2.2 (m.map x) (m.mem.mpr xr)
    have bit:M.mem x B₀↔N.mem (m.map x) B':=be ▸ m.mem.symm
    constructor
    · intro xb
      apply Classical.byContradiction
      intro no
      exact disNewPos _ (moveNew (pos.mpr (bit.mp xb))) (oldSign ts ((sneg _ xX).mp no))
    · intro xa
      apply Classical.byContradiction
      intro no
      exact disPosNeg _ (oldSign tt ((spos _).mp xa)) (moveNew (neg.mpr (fun b=>no (bit.mpr b))))
  have same:k.map (m.map B₀)=AB := by
    apply ZX.1.eq_of_same_members
    intro y
    have oldSub := (image_subset_iff_l (m.composed k).map (m.composed k).inj (m.composed k).full).mpr bsub
    constructor
    · intro hy
      obtain ⟨x,xb,eq⟩:=((m.composed k).full B₀ y).mp hy
      exact eq ▸ (eqBits x (bsub x xb)).mp xb
    · intro hy
      obtain ⟨x,xr,eq⟩:=((m.composed k).full R y).mp (sub y hy)
      exact eq ▸ (m.composed k).mem.mpr ((eqBits x xr).mpr (eq.symm ▸ hy))
  exact ⟨B₀,Ω₀,Q,FW,T₀,S₁,same,bsub,oΩ0,scs⟩

#print axioms vp_given_birth_reverse
end UltimateL.HODSeat.RelativeDegree.Vopenka
