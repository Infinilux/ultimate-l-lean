import UBDerivedMixedFinitePrefix
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M:Structure.{0}} (hZF:M.Models ZF)
local_alias "K" => ZF.modelsKP hZF
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 7000000

set_predicate VpMixedEval / vp_mixed_eval_m (R S s q x) in M using I,hZF.1 :=
  ⟪∃ B,(∀ y,y∈B↔y∈R∨y=S)∧∃ p,kpair_sat_l(p,B,s)∧ob_eval_sat_l(q,p,x)⟫

theorem vp_mixed_subset_prefix_l {ω A P R W r S D:M.Domain}
    (name:Rp_name_d hZF ω A P r) (hw:M.IsOmega ω)
    (fa:M.IsSetFunctionFromTo I A ω W) (product:Fp_product_d hZF ω A P R)
    {G:M.Domain→Prop} (generic:Generic_d M P R P G)
    (j:M.Domain→(extension_l M hZF P R P G).Domain)
    (ground:∀ a,Gval_d M P R P G a (j a))
    {Z₀ T x:(extension_l M hZF P R P G).Domain}
    (value:Qval_d M P R P G r Z₀)
    (seed:Seed (M:=extension_l M hZF P R P G) (j S) Z₀ T)
    (ordS:∀ a,M.mem a S→M.IsOrdinal a)
    (nonempty:∃ y,(extension_l M hZF P R P G).mem y Z₀)
    (alive:La_d T x)
    (sub:∀ y,(extension_l M hZF P R P G).mem y x→
      (extension_l M hZF P R P G).mem y (j D)) :
    ∃ n C L b τ,M.mem n ω∧Fp_stage_d hZF ω A n C L b∧
      Name_d M C τ∧Qval_d M P R P G τ x := by
  let E := extension_l M hZF P R P G
  let O := product.order_l hZF
  let ZE := preserves_zf_l O hZF generic
  let KE := ZF.modelsKP ZE
  let IE := kp_pair_l KE
  obtain ⟨q0,hq0⟩ := generic.inhabited
  obtain ⟨j0,checks,full,inj,ordinals⟩ := check_map_ordinals_l O hZF generic hq0
  have eq:j0=j := funext fun a=>(gval_check_map_l O hZF generic hq0 j0 checks a (j a)).mp (ground a)
  subst j0
  have omega : E.IsOmega (j ω) := image_omega_l (hEN:=ZE.1) j inj full hZF
    (internal_foundation_l O hZF generic) hw (fun Y=>KP.difference_exists_d KE Y (j ω))
  obtain ⟨Z₁,value₁,members⟩ := name.value_l hZF hw fa product generic
  have eqZ : Z₁=Z₀ := qval_unique_l value₁ value
  subst Z₁
  have reals y (hy:E.mem y Z₀) := ((members y).mp hy).function_l hZF hw fa product generic j ground
  have so : ∀ a,E.mem a (j S)→E.IsOrdinal a := by
    intro a aS
    obtain ⟨b,bS,rfl⟩ := (full S a).mp aS
    exact image_ordinal_l j inj full hZF.1 (internal_foundation_l O hZF generic) (ordS b bS)
  obtain ⟨B,mix⟩ := KP.exists_insert KE Z₀ (j S)
  obtain ⟨n,s,p,q,nw,sf,pp,oq,eval⟩ := vp_mixed_parameters ZE omega reals so mix seed alive
  obtain ⟨i,oi,rfl⟩ := (ordinals q).mp oq
  obtain ⟨m,C,L,b,σ,mw,stage,ns,sv⟩ :=
    vp_mixed_sequence_prefix_l hZF name hw fa product generic j ground value S mix nonempty nw sf
  have small := (stage.stage.extension_l hZF product hw mw fa generic).1
  obtain ⟨a,ha⟩ := small.inhabited
  have hb := small.upward a b ha stage.member (stage.top a (small.proper a ha).1)
  have cP : M.MemberSubset C P := fun a ha=>((stage.stage.product_read_l hZF product mw).1 a).mp ha |>.1
  have check (a:M.Domain) : ∃ t,Name_d M C t ∧ Qval_d M P R P G t (j a) := by
    obtain ⟨t,ct,nt,_⟩ := zf_check_l M hZF stage.member a
    obtain ⟨v,vt⟩ := name_value_l (R:=R) (z:=P) (U:=G) (name_conditions_mono_l cP nt)
    have eq : v=j a := (show Gval_d M P R P G a v from ⟨b,t,hb.2,ct,vt⟩).unique_l O hZF generic (ground a)
    exact ⟨t,nt,eq ▸ vt⟩
  obtain ⟨tS,nS,vS⟩ := check S
  obtain ⟨ti,ni,vi⟩ := check i
  let φ : UnarySchema 4 := ⟨closedₛ[vp_mixed_eval_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl]
    vp_mixed_eval_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun k=>[r,tS,σ,ti].get k,fun _=>r⟩
  let η : Env E 4 := ⟨fun k=>[Z₀,j S,s,j i].get k,fun _=>Z₀⟩
  have mix' z : E.mem z B ↔ E.mem z Z₀ ∨ (∀ a,E.mem a z↔E.mem a (j S)) := (mix z).trans
    (or_congr Iff.rfl ⟨fun eq=>eq ▸ fun _=>Iff.rfl,fun h=>ZE.1.eq_of_same_members _ _ h⟩)
  have define y : φ.denote η y↔y=x := by
    have sat : φ.denote η y ↔ VpMixedEval ZE Z₀ (j S) s (j i) y := by
      simp only [φ,schema_eval]; exact VpMixedEval_sp_rule ZE (η.push y) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    refine sat.trans ⟨?_,fun eq=>eq.symm ▸ ⟨B,mix',p,pp,eval⟩⟩
    rintro ⟨C,cr,p',pp',ev⟩
    obtain rfl : C=B := ZE.1.eq_of_same_members _ _ fun z=>(cr z).trans (mix' z).symm
    exact ob_eval_unique_l IE ZE (kpair_unique_l E ZE.1 pp' pp ▸ ev) eval
  obtain ⟨τ,nt,all⟩ := name.prefix_subset_l hZF hw fa product stage mw (od_member_s φ) ρ
    (Fin.cases (Or.inl rfl) (Fin.cases (Or.inr nS) (Fin.cases (Or.inr ns) (Fin.cases (Or.inr ni) (fun k=>k.elim0))))) D
  have values : ∀ k,Qval_d M P R P G (ρ.bound k) (η.bound k) :=
    Fin.cases value (Fin.cases vS (Fin.cases sv (Fin.cases vi (fun k=>k.elim0))))
  have qv := all G generic j ground η values x sub (fun a _=>od_member_sat_l φ η define (j a))
  exact ⟨m,C,L,b,τ,mw,stage,nt,qv⟩

#print axioms vp_mixed_subset_prefix_l
end UltimateL.HODSeat.RelativeDegree.Vopenka
