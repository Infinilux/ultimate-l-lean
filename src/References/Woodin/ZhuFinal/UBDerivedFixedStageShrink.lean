import UBDerivedGroundLabelSet
import UBDerivedTreeSubalphabet
import ColumnZhuPadPair
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (CZ:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CZ
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 5000000

include CZ in
/-- A fixed, genuinely λ-complementing pair can be thinned in the
original ground to a bounded ordinal alphabet adequate for ONE small
forcing. The retained trees have no new positive or negative traces
in any full outer model; in the prescribed forcing their cover is
actual and exact. -/
theorem vp_fixed_stage_tree_shrink (count:∃ d:Nat→M.Domain,Function.Surjective d)
    {w R B Ω Y F T S μ Q L b D U : M.Domain}
    (old:GroundPair Z w R B Ω Y F T S) (inf:M.IsInfiniteCardinal J w μ)
    (qsz:M.CardinalLessOrEqual J Q μ) (O:Cond_order_d M Q L Q)
    (bp:M.mem b Q) (top:∀ p,M.mem p Q→Rd_entry_d p b L)
    (dp:M.IsCartesianProduct J D w w) (pool:Ck_pool_d Q b D U)
    (small:M.CardinalLessOrEqual J U μ) (comp:QComplements Q L w Y F T S) :
    ∃ A j Y₀ F₀ T₀ S₀ Y₁ F₁ T₁ S₁ c,
      M.MemberSubset A Ω∧M.IsSetInjectionFromTo J j A μ∧
      M.IsCartesianProduct J Y₀ w A∧Fseq_space_d J w Y₀ F₀∧
      Tree_d F₀ T₀∧Tree_d F₀ S₀∧
      (∀ t,M.mem t T₀↔M.mem t T∧M.mem t F₀)∧(∀ t,M.mem t S₀↔M.mem t S∧M.mem t F₀)∧
      M.IsCartesianProduct J Y₁ w μ∧Fseq_space_d J w Y₁ F₁∧CoordInj Z w A μ Y₀ Y₁ j c∧
      Tree_d F₁ T₁∧Tree_d F₁ S₁∧
      (∀ t,M.mem t T₁↔M.mem t F₁∧∃ s,M.mem s T₀∧Fseq_recode_d J c s t)∧
      (∀ t,M.mem t S₁↔M.mem t F₁∧∃ s,M.mem s S₀∧Fseq_recode_d J c s t)∧
      QComplements Q L w Y₁ F₁ T₁ S₁ := by
  obtain ⟨real,prod,space,pos,neg,sign⟩:=old
  obtain ⟨τ,nt,deck⟩:=vp_branch_deck_name CZ real.1 inf prod O bp dp pool small comp
  obtain ⟨A,sub,asz,labels⟩:=vp_ground_possible_labels Z CZ count real.1 inf qsz O bp deck
  obtain ⟨j,ji⟩:=asz
  obtain ⟨Y₀,p₀⟩:=ZF.exists_cartesianProduct Z J w A
  obtain ⟨F₀,sp₀⟩:=ZF.fseq_space_exists_l J Z real.1 Y₀
  have ysub:M.MemberSubset Y₀ Y:=fun q qq=>by
    obtain ⟨a,aw,α,αA,pair⟩:=(p₀ q).mp qq
    exact (prod q).mpr ⟨a,aw,α,sub α αA,pair⟩
  obtain ⟨T₀,t₀,tn⟩:=vp_subalphabet_tree Z ysub space sp₀ pos
  obtain ⟨S₀,s₀,sn⟩:=vp_subalphabet_tree Z ysub space sp₀ neg
  obtain ⟨Y₁,p₁⟩:=ZF.exists_cartesianProduct Z J w μ
  obtain ⟨F₁,sp₁⟩:=ZF.fseq_space_exists_l J Z real.1 Y₁
  obtain ⟨c,ci⟩:=exists_coord_inj Z p₀ p₁ ji
  obtain ⟨T₁,t₁,tr,_⟩:=recode_tree_of_inj Z real.1 ci sp₀ sp₁ t₀
  obtain ⟨S₁,s₁,sr,_⟩:=recode_tree_of_inj Z real.1 ci sp₀ sp₁ s₀
  refine ⟨A,j,Y₀,F₀,T₀,S₀,Y₁,F₁,T₁,S₁,c,sub,ji,p₀,sp₀,t₀,s₀,tn,sn,p₁,sp₁,ci,t₁,s₁,tr,sr,?_⟩
  apply (qComplements_iff Q L w Y₁ F₁ T₁ S₁).mpr
  intro r rp _
  let fields:Fin 5→M.Domain:=fun i=>[w,Y₁,F₁,T₁,S₁].get i
  obtain ⟨names,ck⟩:=Classical.axiomOfChoice (fun i=>(zf_check_l M Z rp (fields i)).imp fun _ h=>h.1)
  have named i:=check_name_l M (check_range_l M Z) rp (ck i)
  refine ⟨names,ck,forces_countable CZ O count complement_m complement_m_freeClosed names named rp ?_⟩
  intro G gen rg ξ values
  let ZE:=preserves_zf_l O Z gen
  let KE:=ZF.modelsKP ZE
  let I:=kp_pair_l KE
  have bg:=gen.upward r b rg bp (top r rp)
  obtain ⟨e,ground,h,hv,hd,all⟩:=labels G gen bg
  have same i:ξ.bound i=e.map (fields i):=(ground (fields i)).unique_l O Z gen ⟨r,names i,rg,ck i,values i⟩ |>.symm
  have eq:ξ.bound=fun i=>[e.map w,e.map Y₁,e.map F₁,e.map T₁,e.map S₁].get i:=
    funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2) (Fin.cases (same 3) (Fin.cases (same 4) (fun i=>i.elim0))))))
  have hwE:=image_omega_kp_l e.map e.inj e.full Z KE real.1
  have no:=tp_disjoint_image_l Z ZE e.map e.inj e.full real.1 hwE (ZFC.dc_l J CZ real.1) prod prod space space pos neg
    (fun x hx hy=>by
      obtain ⟨v,vf,vb,lx⟩:=hx
      have xr:=fn0_of_function_l K lx.1
      exact (sign x xr).2.mp hy ((sign x xr).1.mp ⟨v,vf,vb,lx⟩))
  have subE: (extension_l M Z Q L Q G).MemberSubset (e.map A) (e.map Ω):=
    (image_subset_iff_l e.map e.inj e.full).mpr sub
  have prodE:=image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full prod
  have p₀E:=image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full p₀
  have wordsE:=image_fseq_l Z ZE e.map e.inj e.full real.1 hwE space
  have smallE:=image_fseq_l Z ZE e.map e.inj e.full real.1 hwE sp₀
  have tnodes v:(extension_l M Z Q L Q G).mem v (e.map T₀)↔
      (extension_l M Z Q L Q G).mem v (e.map T)∧(extension_l M Z Q L Q G).mem v (e.map F₀):=by
    constructor
    · intro vt;obtain ⟨t,tt,rfl⟩:=(e.full T₀ v).mp vt;exact ⟨e.mem.mpr ((tn t).mp tt).1,e.mem.mpr ((tn t).mp tt).2⟩
    · rintro ⟨vt,vf⟩;obtain ⟨t,tt,rfl⟩:=(e.full T v).mp vt;exact e.mem.mpr ((tn t).mpr ⟨tt,e.mem.mp vf⟩)
  have snodes v:(extension_l M Z Q L Q G).mem v (e.map S₀)↔
      (extension_l M Z Q L Q G).mem v (e.map S)∧(extension_l M Z Q L Q G).mem v (e.map F₀):=by
    constructor
    · intro vt;obtain ⟨t,tt,rfl⟩:=(e.full S₀ v).mp vt;exact ⟨e.mem.mpr ((sn t).mp tt).1,e.mem.mpr ((sn t).mp tt).2⟩
    · rintro ⟨vt,vf⟩;obtain ⟨t,tt,rfl⟩:=(e.full S v).mp vt;exact e.mem.mpr ((sn t).mpr ⟨tt,e.mem.mp vf⟩)
  have posI x:=(recode_projection_image Z ZE e real.1 ci sp₀ sp₁ t₀ tr x).trans
    (vp_subalphabet_projection ZE subE prodE p₀E wordsE smallE tnodes)
  have negI x:=(recode_projection_image Z ZE e real.1 ci sp₀ sp₁ s₀ sr x).trans
    (vp_subalphabet_projection ZE subE prodE p₀E wordsE smallE snodes)
  apply (complement_sat_l ZE ξ).mpr
  change Complement ZE ξ.bound
  rw [eq]
  intro x xr
  refine ⟨fun p n=>?_,?_⟩
  · obtain ⟨b,bf,bb,lx,_⟩:=(posI x).mp p
    obtain ⟨c,cf,cb,mx,_⟩:=(negI x).mp n
    exact no x ⟨b,bf,bb,lx⟩ ⟨c,cf,cb,mx⟩
  · intro nn
    obtain ⟨b,one,lab⟩:=hd.2 x xr
    obtain ⟨bf,sign,lx⟩:=one
    have la n v a α (nv:Rd_entry_d n v b) (va:KPair_d (extension_l M Z Q L Q G) v a α) :
        (extension_l M Z Q L Q G).mem α (e.map A) := by
      obtain ⟨i,_,ia⟩:=lab n ((fn0_function_l KE bf).input_mem_of_pairMember nv) v a α ⟨nv,va⟩
      exact all i α ia
    rcases sign with pos|neg
    · exact (posI x).mpr ⟨b,fn0_function_l KE bf,pos,lx,la⟩
    · exact (nn ((negI x).mpr ⟨b,fn0_function_l KE bf,neg,lx,la⟩)).elim

#print axioms vp_fixed_stage_tree_shrink
end UltimateL.HODSeat.RelativeDegree.Vopenka
