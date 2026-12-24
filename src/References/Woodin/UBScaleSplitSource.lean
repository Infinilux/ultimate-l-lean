import UBScaleSplitMSProbe
import UBScaleSourceFromTests
import UBScaleCollapseAbsorb
import UBScaleSourcePool
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive Stationary Pmax
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
include C in
private theorem woodin_above_omega {w δ : M.Domain} (hw : M.IsOmega w) (wd : Woodin_d I δ) :
    M.mem w δ := by
  obtain ⟨v,_,hv,vd,_,_,_,_⟩ := wd
  have eq := Z.1.eq_of_same_members v w (fun a=>⟨hv.2 w hw.1 a,hw.2 v hv.1 a⟩)
  exact eq ▸ vd
include C in
private theorem woodin_card {δ : M.Domain} (wd : Woodin_d I δ) : M.IsCardinal I δ := by
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := wd
  exact reg.isCardinal
set_option maxHeartbeats 12000000 in
include C in
theorem measured_source_split_ub_comparisons_l {w R B f g : M.Domain}
    (pc : Wd_proper_d I) (real : Baire_d I w R)
    (count : ∃ host : Nat → M.Domain, Function.Surjective host)
    (source : HighComplementSource C w B) (ff : Fn0_d w w f) (gf : Fn0_d w w g) :
    ∃ Λ Y F S, M.IsOrdinal Λ ∧ M.IsCartesianProduct I Y w Λ ∧ Fseq_space_d I w Y F ∧
      Tree_d F S ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w Y F S x ↔ M.mem x B)) ∧
      ∀ n, M.mem n w → ∃ A, M.MemberSubset A R ∧ AllTreeTests Z w A ∧
        ∀ r x y, SplitDecode w f g r x y →
          (M.mem r A ↔ ScaleComparison Z w Λ Y F S n x y) := by
  let hw := real.1
  obtain ⟨host,onto⟩ := count
  obtain ⟨b,ob,stable⟩ := actual_ub_test_stabilizes Z C w R
  obtain ⟨q,bq,wdq⟩ := pc b ob
  have wq := woodin_above_omega C hw wdq
  have qcard : M.IsUncountableCardinal I w q := ⟨woodin_card C wdq,wq⟩
  obtain ⟨Q,Qr,qspace,OQ,qorder⟩ := fseq_collapse_order_l Z hw q
  obtain ⟨D,power⟩ := ZF.exists_powerSet Z Q
  obtain ⟨Dreal,dprod⟩ := ZF.exists_cartesianProduct Z I w w
  obtain ⟨U,pool⟩ := ck_pools_l Z Q Dreal
  let v : Fin 5 → M.Domain := fun i=>[Q,Qr,w,D,U].get i
  obtain ⟨B₀,fin,params⟩ := ZF.finite_params_l I Z hw v
  obtain ⟨T,transT,bt⟩ := KPi.transitive_cover_l (ZF.models_kpi_l Z) B₀
  have qT := transT B₀ bt Q ((params Q).mpr ⟨0,rfl⟩)
  have qrT := transT B₀ bt Qr ((params Qr).mpr ⟨1,rfl⟩)
  have wT := transT B₀ bt w ((params w).mpr ⟨2,rfl⟩)
  have dT := transT B₀ bt D ((params D).mpr ⟨3,rfl⟩)
  have uT := transT B₀ bt U ((params U).mpr ⟨4,rfl⟩)
  obtain ⟨η,cardη,bj⟩ := ZFC.cardinal_rep_l I C T
  obtain ⟨j,jb⟩ := bj.symm Z I
  obtain ⟨κ,eκ,wdκ⟩ := pc η cardη.1
  have wκ := woodin_above_omega C hw wdκ
  have cardκ := woodin_card C wdκ
  have wle := ZF.exists_inclusionInjection Z I (cardκ.1.transitive.memberSubset wκ)
  have inf : M.IsInfiniteCardinal I w κ := ⟨cardκ,wle⟩
  obtain ⟨k,ki⟩ := ZF.exists_inclusionInjection Z I (cardκ.1.transitive.memberSubset eκ)
  have smallT := ZF.exists_compositionInjection Z I jb.1 ki
  obtain ⟨δ,κδ,wd⟩ := pc κ cardκ.1
  have wδ := woodin_above_omega C hw wd
  obtain ⟨v',Vδ,hv',wδ',regδ,strongδ,rankδ,wdrest⟩ := wd
  obtain ⟨Pbig,carrier⟩ := ct_carrier_exists_l I Z w Vδ
  obtain ⟨Rbig,order,_,_⟩ := ct_order_exists_l Z carrier
  obtain ⟨κbig,cardbig,bigbij⟩ := ZFC.cardinal_rep_l I C Pbig
  obtain ⟨kbig,kbigb⟩ := bigbij.symm Z I
  obtain ⟨κm,μ,injP,W,τ,oκm,δκm,wκm,μκm,smallP,powerW,sizeW,τκm⟩ :=
    choose_measure_threshold C pc hw regδ.isCardinal.1 wδ (P:=Pbig)
  obtain ⟨alphabet,Qm,Fm,Tm,Pool,pairm,fsm,treem,smallPool,rows,law⟩ := source κm oκm wκm
  obtain ⟨_,enum,θ,Codes,charts,Λ,Y,F,Vθ,VΛ,_,inj,κθ,θΛ,θreg,θstrong,rθ,Λreg,Λstrong,rΛ,_,
    cht,product,fs,trees⟩ := measured_complement_inaccessible C pc hw smallPool powerW sizeW oκm τκm wκm rows
  obtain ⟨S,tree,nodes,projection⟩ := trees Qm Tm
  have high := complete_pool_every_actual_carrier C rows
  have θabove := θreg.isCardinal.1.transitive κm κθ δ δκm
  have Λabove := Λreg.isCardinal.1.transitive θ θΛ δ θabove
  refine ⟨Λ,Y,F,S,Λreg.isCardinal.1,product,fs,tree,
    fun x fx => (projection x fx).trans ((not_congr (law x fx)).trans ⟨Classical.byContradiction,fun h nh=>nh h⟩),?_⟩
  intro n nw
  obtain ⟨a,fields⟩ := scale_fields_exists Z Λ Y F S n f g
  obtainₛ A,read := ⟪x ∈ R | SplitPackedComparison(w,a,x)⟫
  have sub : M.MemberSubset A R := fun x xa=>((read x).mp xa).1
  have readA x (fx : Fn0_d w w x) : M.mem x A ↔ SplitPackedComparison Z w a x :=
    (read x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l K fx)))
  obtain ⟨α,V,d,L,P,c,E,σ,shell⟩ := bounded_reflected_shell C hw inf transT smallT κδ wδ regδ strongδ rankδ
    (richShellSuite split_packed_query split_packed_query_closed) (fun _ : Fin 1=>a)
  obtain ⟨a₀,aσ⟩ := shell.params 0
  have aP := shell.map.1.1.input_mem_of_pairMember aσ
  have aQ : ∃ z, M.mem z Q ∧ z≠Q := by
    obtain ⟨o,empty,ow⟩ := hw.1.1
    have oq := (qspace o).mpr ⟨o,ow,ds_empty_fun_l I empty⟩
    exact ⟨o,oq,fun eq=>KP.mem_irrefl_d K Q (eq ▸ oq)⟩
  obtain ⟨H,Y',F',S₀,S₁,oH,pair',words',pos,neg,ground,cover⟩ :=
    actual_split_ms_pair_probe_l C shell hw transT OQ qT qrT wT power dT uT dprod pool aP aσ
      (show Woodin_d I δ from ⟨v',Vδ,hv',wδ',regδ,strongδ,rankδ,wdrest⟩)
      rankδ carrier order δκm oκm μκm smallP θabove Λabove θreg θstrong Λreg Λstrong rθ rΛ cht high
      host onto inj.2 product fs tree nodes nw ff gf fields cardbig.1 ⟨kbig,kbigb.1⟩ aQ readA
  have ub := full_ub_from_one_stable_probe C ⟨host,onto⟩ hw qcard bq sub
    (stable q qcard.1.1 bq A sub) qspace OQ qorder oH pair' words' pos neg ground cover
  exact ⟨A,sub,ub,fun r x y dec=>(readA r dec.1).trans (split_packed_comparison_read Z fields ff gf dec)⟩
#print axioms measured_source_split_ub_comparisons_l
end UltimateL.HODSeat.UBScaleSource
