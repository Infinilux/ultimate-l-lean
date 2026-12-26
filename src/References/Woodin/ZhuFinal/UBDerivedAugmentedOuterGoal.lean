import UBDerivedAugmentedFixedGoal
import UBDerivedInverseNativeWoodins
import UBDerivedGivenBirthFixedGoal
import ColumnZhuActualOuterOrdinals
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteOrdGame UltimateL.RouteDM
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
set_option maxHeartbeats 15000000
set_option maxRecDepth 7000

/-- Only the original fixed model and fixed real-only goal. The
ordinal class code Uold is provided BEFORE constructing the inverse.
In the forward callback it is a true checked W object, not just an
ordinal set in the collapse. The actual original model is fully
embedded into the same literal symmetric collapse, with all ordinal
coverage. No arbitrary new-derived-model theorem is assumed here. -/
def VpAugmentedFixedOuterForward {M:Structure.{0}}
    (w0 R Uold x f h E0:M.Domain):Prop:=
  ∀ {W X:Structure.{0}} (CW:W.Models ZFC)(_ZX:X.Models ZF),
    let Z:=ZFC.models_zf_l CW
    let J:=kp_pair_l (ZF.modelsKP Z)
    ∀ {w lam K P L:W.Domain}{F:X.Domain}(j:FullMap W X)
      (_hw:W.IsOmega w)(_card:W.IsInfiniteCardinal J w lam)
      (_wood:∀α,W.mem α lam→∃δ,W.mem δ lam∧W.mem α δ∧Woodin_d J δ)
      (_count:∃d:Nat→W.Domain,Function.Surjective d)
      (_larg:∀a,W.IsOrdinal a→∃m,W.mem a m∧W.IsRegularCardinal J m∧W.IsStrongLimitCardinal J m)
      (η Vη:W.Domain)
      (_heights:W.IsSetFunctionFromTo J η w Vη)
      (_increasing:∀i n κ δ,W.mem i n→Rd_entry_d i κ η→Rd_entry_d n δ η→W.mem κ δ)
      (_sup:∀ξ,W.mem ξ lam↔∃i κ,W.mem i w∧Rd_entry_d i κ η∧W.mem ξ κ)
      (_woodRow:∀i δ,Rd_entry_d i δ η→Woodin_d J δ)
      (low:Levy Z w lam K P L)(g:Generic_d W P L P (fun p=>X.mem (j.map p) F)),
    let Y:=extension_l W Z P L P (fun p=>X.mem (j.map p) F)
    let _ZY:=preserves_zf_l (Levy.poset Z low) Z g
    ∀ (u:FullMap W Y)(_ug:∀a,Gval_d W P L P (fun p=>X.mem (j.map p) F) a (u.map a))
      (r:FullMap Y X)(_rg:∀a y,Gval_d W P L P (fun p=>X.mem (j.map p) F) a y→r.map y=j.map a)
      (i:FullMap M Y)(_io:∀a,Y.IsOrdinal a→∃b,M.IsOrdinal b∧i.map b=a)
      (code S:W.Domain)(T:Y.Domain)(_code:u.map code=i.map Uold)
      (_ordCode:∀a,W.mem a code→W.IsOrdinal a)
      (_omega:u.map w=i.map w0)
      (_sS:Seed (M:=Y) (u.map S) (i.map R) T)
      (_exact:∀a:Y.Domain,La_d T a↔∃b,i.map b=a)
      (_bounded:∀y,X.mem y (r.map (i.map R))↔VpNativeBoundedReal Z j w lam F y)
      (_xr:Y.mem (i.map x) (i.map R))(_fr:Y.mem (i.map f) (i.map R))
      (_hr:Y.mem (i.map h) (i.map R))
      (_eSub:Y.MemberSubset (i.map E0) (i.map R))
      (_goal:GhFixedGoal (M:=Y) (i.map x) (i.map f) (i.map h) (i.map E0) (i.map R)),
      ∃B:Y.Domain,Y.MemberSubset B (i.map R)∧GhFixedGoal (M:=Y) (i.map x) (i.map f) (i.map h) B (i.map R)∧
        VpSymmetricHomWitness CW (w:=w) (lam:=lam) j u (r.map B) (r.map (i.map R)) r

variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K

include Z in
/-- The exact augmented inverse terminal composition. Its only
remaining mathematical input is the actual fixed-goal forward
callback with the true checked class code. Everything from the
actual Prikry and Woodin supply to the two Θ-small original trees
is constructed here; no altered original decoder is used. -/
theorem vp_fixed_goal_of_augmented_outer_zhu
    (count:∃d:Nat→M.Domain,Function.Surjective d)
    {Vext:Structure.{0}} (CVext:Vext.Models ZFC)
    (outer:FullMap M Vext)
    (outerOrd:∀a,Vext.IsOrdinal a→∃b,outer.map b=a)
    (outerCount:∃d:Nat→Vext.Domain,Function.Surjective d)
    (outerLarge:∀a,Vext.IsOrdinal a→∃m,Vext.mem a m∧
      Vext.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CVext))) m∧
      Vext.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CVext))) m)
    {w R S o A V θ x f₀ g₀ E₀ Uold:M.Domain}
    (real:Baire_d J w R)(th:Theta J R θ)
    (adplus:PrincipalADPlus Z R)
    (ordS:∀a,M.mem a S→M.IsOrdinal a)
    (empty:∀a,¬M.mem a o)
    (max:∀P,(∀q,M.mem q P→M.IsOrdinal q)→
      ∃c,M.mem c R∧∀y,M.mem y R→RelLe o c y→RelativeIncl R P S y)
    (uo:∀a,M.mem a Uold→M.IsOrdinal a)
    (seed:Seed (M:=M) A R V)(aSub:M.MemberSubset A R)(all:∀a,La_d V a)
    (xr:M.mem x R)(fr:M.mem f₀ R)(gr:M.mem g₀ R)
    (eSub:M.MemberSubset E₀ R)(goal:GhFixedGoal (M:=M) x f₀ g₀ E₀ R)
    (forward:VpAugmentedFixedOuterForward w R Uold x f₀ g₀ E₀):
    ∃B C α β,GhFixedGoal (M:=M) x f₀ g₀ B R∧M.MemberSubset B R∧GhTwoSuslin Z w R B∧Cm_d R B C∧
      M.mem α θ∧M.mem β θ∧GhOrdinaryProjection Z w α B∧GhOrdinaryProjection Z w β C:=by
  classical
  have adp:=adplus
  obtain ⟨w',θ',real',th',ad,dc',inf,ordDet⟩:=adp
  have we:w'=w:=real'.1.eq_l Z.1 real.1
  have dc:Dc_d J w:=we ▸ dc'
  obtain ⟨Sbase,Sinfty,U,D,Uμ,F,P,L,b,z,pack,sSeed,oS,allS,degs,mu,space,O,pc,order,bp,ze,zf,top,
    τ,C,p₀,name,law,τod,tree,pair,src⟩:=vp_actual_prikry_woodins_augmented Z real ad dc ordS inf empty max uo seed aSub all
  have ult:=relative_martin_maximal Z real ad degs mu
  have cc:=relative_martin_complete Z real dc degs mu
  have pp: M.mem p₀ P:=(pc p₀).mpr ⟨z,C,pair,tree⟩
  obtain ⟨enum,onto⟩:=count
  obtain ⟨Go,geno,pGo,bGo,gen,outerCheck,envelope,outerGround,envRead⟩:=
    zhu_actual_outer_inner_envelope Z CVext outer O pp
      (fun eq=>KP.mem_irrefl_d K P (eq ▸ pp)) outerCount bp top
  let G:=Go ∘ outer.map
  have pG:G p₀:=pGo
  have bg:G b:=bGo
  let E:=extension_l M Z P L P G
  let ZE:=preserves_zf_l O Z gen
  obtain ⟨m,g,T,eo,ground,realE,gv,tp,codeHod,gf,fits,capture,ω,B,B₀,Q,C',supply,wood⟩:=src G gen pG bg
  obtain ⟨lam,T₀,U₀,Q₀,S₀,B₀',L₀,X₀,P',R',G₀,F₀,E₀',H₀,comp,infW,cofWood,cofInacc,Qa,La,ne,Oa,master⟩:=
    vp_actual_inverse_native_L_woodins Z ZE m real dc realE capture supply wood eo oS tp sSeed allS
  obtain ⟨enumE,ontoE⟩:=extension_countable_l (B:=P) (R:=L) (z:=P) (G:=G) Z enum onto
  obtain ⟨p,pp⟩:=ne
  obtain ⟨H,gg,pH⟩:=internal_generic_l Oa enumE ontoE pp (fun eq=>KP.mem_irrefl_d (ZF.modelsKP ZE) Qa (eq ▸ pp))
  let X:=extension_l E ZE Qa La Qa H
  let ZX:=preserves_zf_l Oa ZE gg
  obtain ⟨k,Fbig,Fsub,genW,r,rg,Rstar,S1,U1,re,se,sY,bounded,hh,carry,u,ug,oldSCS⟩:=master H gg
  obtain ⟨h₀,honto,align⟩:=hh
  let W:=hb_model_l ZE T
  let CW:=hb_model_zfc_l ZE T
  let ZW:=hb_model_zf_l ZE T
  let j:FullMap W E:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,ba,eq⟩=>eq ▸ ba⟩⟩
  let jX:=j.composed k
  let ouW:=j.composed envelope
  have ordE:=zhu_actual_outer_ordinals Z CVext outer O outerOrd geno gen outerCheck envelope outerGround envRead
  have ordW : ∀a,(extension_l Vext (ZFC.models_zf_l CVext) (outer.map P) (outer.map L) (outer.map P) Go).IsOrdinal a→∃b,ouW.map b=a := by
    intro a ha
    obtain ⟨v,ov,va⟩:=ordE a ha
    exact ⟨⟨v,ha_ordinal_l ZE false T ov⟩,va⟩
  have OW:=image_cond_order_l K (ZFC.models_zf_l CVext).1 outer.map outer.inj outer.full O
  have ow:=image_omega_kp_l outer.map outer.inj outer.full Z (ZF.modelsKP (ZFC.models_zf_l CVext)) real.1
  have larg:=zhu_inverse_cofinal_inacc CVext ow OW geno outerCheck outerGround outerLarge CW ouW ordW
  let Y:=extension_l W ZW P' R' P' (fun q=>X.mem (k.map q.val) Fbig)
  let ZY:=preserves_zf_l (Levy.poset ZW comp.native) ZW genW
  let N:=relativeModel ZY U1
  let ni:FullMap N Y:=⟨Subtype.val,(la_inner_l ZY sY.transitive).inj,(la_inner_l ZY sY.transitive).full⟩
  let i:FullMap M Y:=h₀.composed ni
  have old q:r.map (i.map q)=k.map (m.map q):=align q
  have rp:i.map R=Rstar:=r.inj ((old R).trans re.symm)
  have io:∀a,Y.IsOrdinal a→∃b,M.IsOrdinal b∧i.map b=a:=by
    intro a oa
    let a0:N.Domain:=⟨a,la_ordinal_l U1 (ZF.models_kpi_l ZY) sY.transitive oa⟩
    obtain ⟨b,hb⟩:=honto a0
    have eq:i.map b=a:=congrArg Subtype.val hb
    exact ⟨b,(KP.kp_ord_image_l K (ZF.modelsKP ZY) i.map i.inj i.full).mpr (eq.symm ▸ oa),eq⟩
  have exactN:∀a:Y.Domain,La_d U1 a↔∃b,i.map b=a:=by
    intro a
    constructor
    · intro ha
      obtain ⟨b,hb⟩:=honto ⟨a,ha⟩
      exact ⟨b,congrArg Subtype.val hb⟩
    · rintro ⟨b,rfl⟩
      exact (h₀.map b).property
  have S_hod:Hb_d T (m.map Sinfty):=by
    have so:Ob_d T (m.map Sinfty):=(ordered_pair_ob ZE tp).1
    exact ha_of_members_l ZE (oa_bracket_l.mpr so) (fun a aS=>by
      obtain ⟨b,bS,rfl⟩:=(m.full Sinfty a).mp aS
      exact ha_ordinal_l ZE false T ((KP.kp_ord_image_l K (ZF.modelsKP ZE) m.map m.inj m.full).mp (oS b bS)))
  let Sw:W.Domain:=⟨m.map Sinfty,S_hod⟩
  let code:W.Domain:=⟨m.map Uold,codeHod⟩
  have SwEq:u.map Sw=S1:=r.inj ((rg Sw _ (ug Sw)).trans se.symm)
  have codeEq:u.map code=i.map Uold:=r.inj ((rg code _ (ug code)).trans (old Uold).symm)
  have codeOrd:∀a,W.mem a code→W.IsOrdinal a:=by
    intro a ha
    obtain ⟨b,bu,eq⟩:=(m.full Uold a.val).mp ha
    have ao:E.IsOrdinal a.val:=eq ▸ (KP.kp_ord_image_l K (ZF.modelsKP ZE) m.map m.inj m.full).mp (uo b bu)
    exact (KP.kp_ord_image_l (ZF.modelsKP ZW) (ZF.modelsKP ZE) j.map j.inj j.full).mpr ao
  have omegaEq:u.map ω=i.map w:=(image_omega_kp_l u.map u.inj u.full ZW (ZF.modelsKP ZY) supply.omega).eq_l ZY.1
    (image_omega_kp_l i.map i.inj i.full Z (ZF.modelsKP ZY) real.1)
  have allOrd a (oa:E.IsOrdinal a):∃ b,M.IsOrdinal b∧m.map b=a:=by
    obtain ⟨b,rfl⟩:=eo a oa
    exact ⟨b,(KP.kp_ord_image_l K (ZF.modelsKP ZE) m.map m.inj m.full).mpr oa,rfl⟩
  let enumW:Nat→W.Domain:=fun n=>if h:Hb_d T (enumE n) then ⟨enumE n,h⟩ else ω
  have ontoW:Function.Surjective enumW:=by
    intro a
    obtain ⟨n,hn⟩:=ontoE a.val
    refine ⟨n,Subtype.ext ?_⟩
    simp [enumW,hn,a.property]
  have firstGoal:GhFixedGoal (M:=Y) (i.map x) (i.map f₀) (i.map g₀) (i.map E₀) (i.map R):=
    (fixed_truth_shared ZY Z i R x f₀ g₀ E₀).mp goal
  obtain ⟨J0,Jsub,Jgoal,Jhom⟩:=forward CW ZX jX supply.omega infW cofWood ⟨enumW,ontoW⟩ larg B B₀ supply.fn supply.increasing comp.supremum wood comp.native genW
    u ug r rg i io code Sw U1 codeEq codeOrd omegaEq (rp.symm ▸ SwEq.symm ▸ sY) exactN
    (rp.symm ▸ bounded) (i.mem.mpr xr) (i.mem.mpr fr) (i.mem.mpr gr)
    ((image_subset_iff_l i.map i.inj i.full).mpr eSub) firstGoal
  have JsubX:X.MemberSubset (r.map J0) (k.map (m.map R)):=old R ▸ (image_subset_iff_l r.map r.inj r.full).mpr Jsub
  have JgoalX:GhFixedGoal (M:=X) (k.map (m.map x)) (k.map (m.map f₀)) (k.map (m.map g₀)) (r.map J0) (k.map (m.map R)):=by
    have t:=(fixed_truth_shared ZX ZY r (i.map R) (i.map x) (i.map f₀) (i.map g₀) J0).mp Jgoal
    rw [old,old,old,old] at t
    exact t
  exact vp_given_birth_fixed_goal Z CW ZX jX u ⟨enum,onto⟩ ⟨enumW,ontoW⟩ real ad dc oS degs mu space ult cc O bp top
    pc order gen bg m ground allOrd gf fits xr j k (fun _=>rfl) comp.native genW ug r rg
    (fun y=>re ▸ bounded y) supply.omega infW cofInacc JsubX (old R ▸ Jhom) th JgoalX

#print axioms vp_fixed_goal_of_augmented_outer_zhu
end UltimateL.HODSeat.RelativeDegree.Vopenka
