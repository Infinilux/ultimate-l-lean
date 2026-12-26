import UBDerivedActualPrikryWoodinsExact
import UBDerivedInverseNativeWoodins
import UBDerivedGivenBirthFixedGoal
import ColumnDMInversePrincipalWitness
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteOrdGame UltimateL.RouteDM
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
set_option maxHeartbeats 15000000

/-- Exactly the fixed-query instance of forward new-derived-model
Σ²₁ reflection still needed here. It is NOT assumed proved.
The premise is one actual symmetric principal AD+ candidate:
A is constructible from a checked W parameter and the literal R*,
and E is in its actual L(A,R*). Hence A is in the standard new Γ+.
No claim that the entire full-collapse model is a determinacy model,
no assertion that a larger arbitrary candidate pointclass is Γ+,
and no moved-generator invariance are included. The final witness
is the same finite real-only query in an actual bounded-birth Hom*
pointset, the exact consequence of the forward Zhu theorem needed
by the already verified inverse. -/
def VpFixedZhuForward : Prop :=
  ∀ {W X:Structure.{0}} (CW:W.Models ZFC)(_ZX:X.Models ZF),
    let Z:=ZFC.models_zf_l CW
    let J:=kp_pair_l (ZF.modelsKP Z)
    ∀ {w lam K P L:W.Domain}{F:X.Domain} (j:FullMap W X)
      (_hw:W.IsOmega w)(_card:W.IsInfiniteCardinal J w lam)
      (_wood:∀α,W.mem α lam→∃δ,W.mem δ lam∧W.mem α δ∧Woodin_d J δ)
      (low:Levy Z w lam K P L)(g:Generic_d W P L P (fun p=>X.mem (j.map p) F)),
    let Y:=extension_l W Z P L P (fun p=>X.mem (j.map p) F)
    let ZY:=preserves_zf_l (Levy.poset Z low) Z g
    ∀ (u:FullMap W Y) (_ug:∀ a,Gval_d W P L P (fun p=>X.mem (j.map p) F) a (u.map a))
      (r:FullMap Y X)(_rg:∀a y,Gval_d W P L P (fun p=>X.mem (j.map p) F) a y→r.map y=j.map a)
      {S:W.Domain}{Rstar U A V E x f h:Y.Domain}
      (_bounded:∀ y,X.mem y (r.map Rstar)↔VpNativeBoundedReal Z j w lam F y)
      (_sS:Seed (M:=Y) (u.map S) Rstar U)
      (_aIn:La_d U A)(_aSub:Y.MemberSubset A Rstar)
      (sA:Seed (M:=Y) A Rstar V)
      (_ad:PrincipalADPlus (la_model_zf_l V ZY sA.transitive) (sA.real ZY))
      (_eIn:La_d V E)(_eSub:Y.MemberSubset E Rstar)
      (_xr:Y.mem x Rstar)(_fr:Y.mem f Rstar)(_hr:Y.mem h Rstar)
      (_goal:GhFixedGoal (M:=Y) x f h E Rstar),
      ∃ B:Y.Domain,Y.MemberSubset B Rstar∧GhFixedGoal (M:=Y) x f h B Rstar∧
        VpSymmetricHomWitness CW (w:=w) (lam:=lam) j u (r.map B) (r.map Rstar) r

variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K

include Z in
/-- End-to-end original maximal branch, CONDITIONAL only on the
explicit fixed-query forward source above. All actual inverse
constructions, original Γ+ candidate, and the arbitrary bounded-birth
descent are genuine lemmas, with neither a guessed positive root
nor a substituted original real. -/
theorem vp_fixed_goal_of_native_zhu
    (forward:VpFixedZhuForward)
    (count:∃d:Nat→M.Domain,Function.Surjective d)
    {w R S o A V θ x f₀ g₀ E₀:M.Domain}
    (real:Baire_d J w R)(th:Theta J R θ)
    (adplus:PrincipalADPlus Z R)
    (ordS:∀a,M.mem a S→M.IsOrdinal a)
    (empty:∀a,¬M.mem a o)
    (max:∀P,(∀q,M.mem q P→M.IsOrdinal q)→
      ∃c,M.mem c R∧∀y,M.mem y R→RelLe o c y→RelativeIncl R P S y)
    (seed:Seed (M:=M) A R V)(aSub:M.MemberSubset A R)(all:∀a,La_d V a)
    (xr:M.mem x R)(fr:M.mem f₀ R)(gr:M.mem g₀ R)
    (eSub:M.MemberSubset E₀ R)(goal:GhFixedGoal (M:=M) x f₀ g₀ E₀ R):
    ∃B C α β,GhFixedGoal (M:=M) x f₀ g₀ B R∧M.MemberSubset B R∧GhTwoSuslin Z w R B∧Cm_d R B C∧
      M.mem α θ∧M.mem β θ∧GhOrdinaryProjection Z w α B∧GhOrdinaryProjection Z w β C:=by
  classical
  have adp:=adplus
  obtain ⟨w',θ',real',th',ad,dc',inf,ordDet⟩:=adp
  have we:w'=w:=real'.1.eq_l Z.1 real.1
  have dc:Dc_d J w:=we ▸ dc'
  obtain ⟨Sinfty,U,D,Uμ,F,P,L,b,z,sSeed,oS,allS,degs,mu,space,O,pc,order,bp,ze,zf,top,
    τ,C,p₀,name,law,τod,tree,pair,src⟩:=vp_actual_prikry_woodins_exact Z real ad dc ordS inf empty max seed aSub all
  have ult:=relative_martin_maximal Z real ad degs mu
  have cc:=relative_martin_complete Z real dc degs mu
  have pp: M.mem p₀ P:=(pc p₀).mpr ⟨z,C,pair,tree⟩
  have cnt := count
  obtain ⟨enum,onto⟩:=cnt
  obtain ⟨G,gen,pG⟩:=internal_generic_l O enum onto pp (fun eq=>KP.mem_irrefl_d K P (eq ▸ pp))
  have bg:G b:=gen.upward p₀ b pG bp (top p₀ pp)
  let E:=extension_l M Z P L P G
  let ZE:=preserves_zf_l O Z gen
  obtain ⟨m,g,T,eo,ground,realE,gv,tp,gf,fits,capture,ω,B,B₀,Q,C',supply,wood⟩:=src G gen pG bg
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
  let Y:=extension_l W ZW P' R' P' (fun q=>X.mem (k.map q.val) Fbig)
  let ZY:=preserves_zf_l (Levy.poset ZW comp.native) ZW genW
  have rp:(h₀.map R).val=Rstar:=r.inj ((align R).trans re.symm)
  obtain ⟨V1,sA,aSub1,aIn,ad1,eIn,eSub1,goal1⟩:=
    inverse_principal_fixed_witness Z ZY sY h₀ honto rp seed all adplus aSub eSub goal
  have S_hod:Hb_d T (m.map Sinfty):=by
    have so:Ob_d T (m.map Sinfty):=(ordered_pair_ob ZE tp).1
    exact ha_of_members_l ZE (oa_bracket_l.mpr so) (fun a aS=>by
      obtain ⟨b,bS,rfl⟩:=(m.full Sinfty a).mp aS
      exact ha_ordinal_l ZE false T ((KP.kp_ord_image_l K (ZF.modelsKP ZE) m.map m.inj m.full).mp (oS b bS)))
  let Sw:W.Domain:=⟨m.map Sinfty,S_hod⟩
  have SwEq:u.map Sw=S1:=r.inj ((rg Sw _ (ug Sw)).trans se.symm)
  have xr1:Y.mem (h₀.map x).val Rstar:=rp ▸ h₀.mem.mpr xr
  have fr1:Y.mem (h₀.map f₀).val Rstar:=rp ▸ h₀.mem.mpr fr
  have gr1:Y.mem (h₀.map g₀).val Rstar:=rp ▸ h₀.mem.mpr gr
  obtain ⟨J0,Jsub,Jgoal,Jhom⟩:=forward CW ZX jX supply.omega infW cofWood comp.native genW u ug r rg
    bounded (SwEq.symm ▸ sY) aIn aSub1 sA ad1 eIn eSub1 xr1 fr1 gr1 goal1
  have JsubX:X.MemberSubset (r.map J0) (k.map (m.map R)):=re ▸ (image_subset_iff_l r.map r.inj r.full).mpr Jsub
  have JgoalX:GhFixedGoal (M:=X) (k.map (m.map x)) (k.map (m.map f₀)) (k.map (m.map g₀)) (r.map J0) (k.map (m.map R)):=by
    have t:=(fixed_truth_shared ZX ZY r Rstar (h₀.map x).val (h₀.map f₀).val (h₀.map g₀).val J0).mp Jgoal
    rw [align,align,align,re] at t
    exact t
  have allOrd a (oa:E.IsOrdinal a):∃ b,M.IsOrdinal b∧m.map b=a:=by
    obtain ⟨b,rfl⟩:=eo a oa
    exact ⟨b,(KP.kp_ord_image_l K (ZF.modelsKP ZE) m.map m.inj m.full).mpr oa,rfl⟩
  let enumW:Nat→W.Domain:=fun n=>if h:Hb_d T (enumE n) then ⟨enumE n,h⟩ else ω
  have ontoW:Function.Surjective enumW:=by
    intro a
    obtain ⟨n,hn⟩:=ontoE a.val
    refine ⟨n,Subtype.ext ?_⟩
    simp [enumW,hn,a.property]
  exact vp_given_birth_fixed_goal Z CW ZX jX u count ⟨enumW,ontoW⟩ real ad dc oS degs mu space ult cc O bp top
    pc order gen bg m ground allOrd gf fits xr j k (fun _=>rfl) comp.native genW ug r rg
    (fun y=>re ▸ bounded y) supply.omega infW cofInacc JsubX (re ▸ Jhom) th JgoalX

#print axioms vp_fixed_goal_of_native_zhu
end UltimateL.HODSeat.RelativeDegree.Vopenka
