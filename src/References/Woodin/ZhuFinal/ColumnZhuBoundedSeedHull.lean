import ColumnZhuRegularTraceHull
import ColumnZhuOrdinalSeedDecomp
import ColumnOrdinalRealZFC
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.RankMarker
variable {M:Structure.{0}} (AC:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l AC
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

include AC in
/-- The needed Harrington–Kechris bounded hull, in a genuine ZFC
relative model: a regular uncountable ordinal code can be truncated
at a literal alpha, and a fixed real obtained at a literal level
beta, both strictly below kappa. -/
theorem zhu_bounded_seed_hull {w κ A S x y:M.Domain}
    (hw:M.IsOmega w) (wk:M.mem w κ) (reg:M.IsRegularCardinal J κ)
    (sub:M.MemberSubset A κ) (xf:Fn0_d w w x) (yf:Fn0_d w w y)
    (seed:Seed (M:=M) A x S) (all:∀z,La_d S z):
    ∃α Q V β D,M.mem α κ∧(∀a,M.mem a Q↔M.mem a A∧M.mem a α)∧
      Seed (M:=M) Q x V∧M.mem β κ∧Ja_d V β D∧M.mem y D:=by
  let kpi:=ZF.models_kpi_l Z
  obtain ⟨p,pa,tc⟩:=seed
  obtain ⟨Tx,tx⟩:=ZF.tc_exists_l J Z x
  obtain ⟨Ty,ty⟩:=ZF.tc_exists_l J Z y
  have countedTc {r T:M.Domain} (rf:Fn0_d w w r) (tt:Tc_d r T):M.CardinalLessOrEqual J T w:=by
    obtain ⟨U,_h,tr,ru,hf,inj⟩:=actual_real_hc_zf Z hw rf
    obtain ⟨g,gi⟩:=ZF.exists_inclusionInjection Z J (tt.2.2 U tr ru)
    exact ZF.exists_compositionInjection Z J gi ⟨fn0_function_l K hf,fun a b i ai bi=>
      inj a (hf.bound_l ai).1 b (hf.bound_l bi).1 i (hf.bound_l ai).2 ai bi⟩
  have txc:=countedTc xf tx
  have tyc:=countedTc yf ty
  obtainₛ B,br:=⟪Tx∪Ty⟫
  have bc:=ZF.countable_union_two_l J Z hw txc tyc br
  let v:Fin 5→M.Domain:=fun i=>[S,A,p,κ,Tx].get i
  obtain ⟨P,pfin,pr⟩:=ZF.finite_params_l J Z hw v
  obtainₛ Mark,mr:=⟪B∪P⟫
  have mc:=ZF.countable_union_two_l J Z hw bc (ZF.finite_countable_l J Z hw pfin) mr
  have xm:M.mem x Mark:=(mr x).mpr (.inl ((br x).mpr (.inl tx.2.1)))
  have _ym:M.mem y Mark:=(mr y).mpr (.inl ((br y).mpr (.inr ty.2.1)))
  have txm:M.MemberSubset Tx Mark:=fun a aa=>(mr a).mpr (.inl ((br a).mpr (.inl aa)))
  have tym:M.MemberSubset Ty Mark:=fun a aa=>(mr a).mpr (.inl ((br a).mpr (.inr aa)))
  have vm i:M.mem (v i) Mark:=(mr _).mpr (.inr ((pr _).mpr ⟨i,rfl⟩))
  have sm:M.mem S Mark:=vm 0
  have am:M.mem A Mark:=vm 1
  have pm:M.mem p Mark:=vm 2
  have km:M.mem κ Mark:=vm 3
  have tm:M.mem Tx Mark:=vm 4
  let φ:=ghReady_m (.newest:Term 1)
  have cl:φ.FreeClosed:=ghReady_m_freeClosed _ rfl
  let test:Lr_formula:=⟨1,φ,cl⟩
  obtain ⟨η,U,rank,_,mu,ref⟩:=ZF.lr_finite_l J Z [test] Mark
  have tr:=v_transitive_l J rank
  have mU:=tr Mark mu
  have sU:=mU S sm
  have kU:=mU κ km
  have kx:M.MemberSubset κ U:=tr κ kU
  let nU:Nonempty {a // M.mem a U}:=⟨⟨S,sU⟩⟩
  have ready:GhReady_d S:=⟨jensen_ready_of_self Z all,all_jensen_values_of_zf Z,gh_has_basis_of_zf Z⟩
  let ρ:Env M 1:=⟨fun _=>S,fun _=>S⟩
  let ν:Env (rt_model_l U nU) 1:=⟨fun _=>⟨S,sU⟩,fun _=>⟨S,sU⟩⟩
  have rr:Lr_reflect_d (M:=M) φ U:=ref test (.head _)
  have inside:Formula.satisfies ν φ:=(sc_relative_sat_l tr nU φ cl ν (ρ.push U) .newest
    (fun i=>.bound i.succ) rfl (fun i=>Fin.cases rfl (fun t=>t.elim0) i)).mp
      ((rr ρ (fun _=>sU)).mp ((ghReady_sat_l Z.1 ρ .newest).mpr ready))
  obtain ⟨c,R,mdl,mem⟩:=smdl_membership_l J Z ⟨S,sU⟩
  let native:Smem_d J c U R:=⟨mdl,mem⟩
  obtain ⟨α,H,d,_rel,μ,aκ,_wa,mκ,hs,he,mH,hm,trace⟩:=
    zhu_regular_trace_hull AC hw wk reg mdl mU mc kx
  obtain ⟨D,F,j,e,E,dt,iso,ji,inv,bsm,emap⟩:=selem_collapse_l Z hw tr native hs he
  have fn:=fn0_function_l K iso.function
  have fixed z (za:M.mem z α):Rd_entry_d z z F:=by
    obtain ⟨z',_,zz⟩:=fn.2.2 z ((trace z).mp za).1
    have eq:=mc_fixed_transitive_l kpi (reg.isCardinal.1.mem aκ).transitive (fun z za=>((trace z).mp za).1) za
      (iso.toMc_map_d.canonical_l kpi dt zz)
    exact eq.symm ▸ zz
  have fixedTx z (zt:M.mem z Tx):Rd_entry_d z z F:=by
    obtain ⟨z',_,zz⟩:=fn.2.2 z (mH z (txm z zt))
    have eq:=mc_fixed_transitive_l kpi tx.1 (fun z zt=>mH z (txm z zt)) zt (iso.toMc_map_d.canonical_l kpi dt zz)
    exact eq.symm ▸ zz
  have fixedTy z (zt:M.mem z Ty):Rd_entry_d z z F:=by
    obtain ⟨z',_,zz⟩:=fn.2.2 z (mH z (tym z zt))
    have eq:=mc_fixed_transitive_l kpi ty.1 (fun z zt=>mH z (tym z zt)) zt (iso.toMc_map_d.canonical_l kpi dt zz)
    exact eq.symm ▸ zz
  have xfix:=fixedTx x tx.2.1
  have yfix:=fixedTy y ty.2.1
  have xD:=fn.output_mem_of_pairMember xfix
  have yD:=fn.output_mem_of_pairMember yfix
  obtain ⟨T1,tD,tF⟩:=fn.2.2 Tx (mH Tx tm)
  have eqT:=mc_fixed_subset_l kpi tx.1 (fun z zt=>mH z (txm z zt)) (show M.MemberSubset Tx Tx from fun _ h=>h)
    (iso.toMc_map_d.canonical_l kpi dt tF)
  subst T1
  obtain ⟨Q,qD,aF⟩:=fn.2.2 A (mH A am)
  obtain ⟨V,vD,sF⟩:=fn.2.2 S (mH S sm)
  obtain ⟨q,qD',pF⟩:=fn.2.2 p (mH p pm)
  have read z:M.mem z Q↔M.mem z A∧M.mem z α:=by
    constructor
    · intro zq
      obtain ⟨a,az⟩:=iso.onto z (dt Q qD z zq)
      have aA:=(iso.member a A z Q az aF).mpr zq
      have aa: M.mem a α:=(trace a).mpr ⟨fn.input_mem_of_pairMember az,sub a aA⟩
      have eq:=fn.1.2 _ _ _ az (fixed a aa)
      exact ⟨eq.symm ▸ aA,eq.symm ▸ aa⟩
    · rintro ⟨zA,za⟩
      exact (iso.member z A z Q (fixed z za) aF).mp zA
  let nD:Nonempty {a // M.mem a D}:=⟨⟨V,vD⟩⟩
  let ηD:Env (rt_model_l D nD) 1:=⟨fun _=>⟨V,vD⟩,fun _=>⟨V,vD⟩⟩
  have si:Formula.satisfies ηD φ:=(smem_formula_l J bsm nD φ ηD).mpr
    ((smap_source_l J Z hw bsm.1 native.1 emap φ cl ⟨ηD.bound,ηD.free⟩ ⟨ν.bound,ν.free⟩
      (fun _=>(inv S V).mpr sF)).mpr ((smem_formula_l J native nU φ ν).mp inside))
  have good:GhReadyAt (M:=M) V D vD:=(ghReady_sat_l (rt_model_ext_l Z.1 dt nD) ηD .newest).mp si
  let ψ:Formula 1 5:=zhuOrdinalSeedDecomp_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have dp:ψ.IsDelta0:=zhuOrdinalSeedDecomp_delta _ _ _ _ _
  have cp:ψ.FreeClosed:=zhuOrdinalSeedDecomp_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl
  let ρU:Env (smdl_structure_l J (R:=R) native.1.2.1) 5:=
    ⟨fun i=>[⟨A,mU A am⟩,⟨x,mU x xm⟩,⟨S,sU⟩,⟨p,mU p pm⟩,⟨Tx,mU Tx tm⟩].get i,fun _=>⟨S,sU⟩⟩
  let ρD:Env (smdl_structure_l J (R:=E) bsm.1.2.1) 5:=
    ⟨fun i=>[⟨Q,qD⟩,⟨x,xD⟩,⟨V,vD⟩,⟨q,qD'⟩,⟨Tx,tD⟩].get i,fun _=>⟨V,vD⟩⟩
  have original:=zhu_ordinal_seed_decomp Z (fun a aA=>reg.isCardinal.1.mem (sub a aA)) pa tc tx
  have truthU:Formula.satisfies ρU ψ:=(smem_delta_image_l J native tr dp ρU).mpr
    ((zhuOrdinalSeedDecomp_sat_l Z Z _ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr original)
  have hp:∀i,M.PairMember J (ρD.bound i).val (ρU.bound i).val j:=
    Fin.cases ((inv A Q).mpr aF) (Fin.cases ((inv x x).mpr xfix)
      (Fin.cases ((inv S V).mpr sF) (Fin.cases ((inv p q).mpr pF) (Fin.cases ((inv Tx Tx).mpr tF) (fun i=>i.elim0)))))
  have truthD:Formula.satisfies ρD ψ:=(smap_source_l J Z hw bsm.1 native.1 emap ψ cp ρD ρU hp).mpr truthU
  have dec:ZhuOrdinalSeedDecomp (M:=M) Q x V q Tx:=
    (zhuOrdinalSeedDecomp_sat_l Z Z _ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
      ((smem_delta_image_l J bsm dt dp ρD).mp truthD)
  have seed':Seed (M:=M) Q x V:=zhu_ordinal_seed_decomp_sound tx dec
  obtain ⟨β,_,lev,ht,_⟩:=gh_ready_limit Z dt vD good
  have βD:M.MemberSubset β D:=fun a ab=>((ht a).mp ab).1
  obtain ⟨h,hi⟩:=ZF.exists_inclusionInjection Z J βD
  obtain ⟨g,gi⟩:=hm
  have bsmall:=ZF.exists_compositionInjection Z J hi ji.1
  obtain ⟨i,ii⟩:=bsmall
  have bμ:=ZF.exists_compositionInjection Z J ii gi
  have bκ:M.mem β κ:=by
    have no:=ZF.cardinal_not_le_member_l J Z reg.isCardinal mκ
    rcases KP.ordinal_trichotomy_l K lev.1 reg.isCardinal.1 with eq|lt|gt
    · exact (no (eq ▸ bμ)).elim
    · exact lt
    · obtain ⟨g,gg⟩:=ZF.exists_inclusionInjection Z J (lev.1.transitive.memberSubset gt)
      obtain ⟨f,ff⟩:=bμ
      exact (no (ZF.exists_compositionInjection Z J gg ff)).elim
  exact ⟨α,Q,V,β,D,aκ,read,seed',bκ,lev,yD⟩
#print axioms zhu_bounded_seed_hull
end UltimateL.RouteCol
