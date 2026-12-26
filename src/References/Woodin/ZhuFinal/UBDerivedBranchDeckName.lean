import UBDerivedBranchDeck
import UltimateL_TreeComplement
import YesMetaZFC.Model.Forcing.Maximum.Bounded
import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeRank
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (CZ : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CZ
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

noncomputable def vpBranchDeckSchema:UnarySchema 7:=
  ⟨closedₛ vp_branch_deck_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩

theorem vp_branch_deck_schema_read {N:Structure.{0}} (ZN:N.Models ZF) (ρ:Env N 7) (h:N.Domain):
    vpBranchDeckSchema.denote ρ h↔VpBranchDeck ZN (ρ.bound 6) (ρ.bound 5) (ρ.bound 4)
      (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) h := by
  simp only [vpBranchDeckSchema,schema_eval]
  exact vp_branch_deck_sat_l ZN (ρ.push h) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

include CZ in
theorem vp_branch_deck_name {w Ω Y F T S μ Q L b D U : M.Domain}
    (hw:M.IsOmega w) (inf:M.IsInfiniteCardinal J w μ)
    (prod:M.IsCartesianProduct J Y w Ω) (O:Cond_order_d M Q L Q)
    (bp:M.mem b Q) (dprod:M.IsCartesianProduct J D w w)
    (pool:Ck_pool_d Q b D U) (sz:M.CardinalLessOrEqual J U μ)
    (comp:QComplements Q L w Y F T S) :
    ∃ τ,Name_d M Q τ ∧ ∀ G (gen:Generic_d M Q L Q G),G b→
      let E:=extension_l M Z Q L Q G
      let ZE:=preserves_zf_l O Z gen
      ∃ e:FullMap M E, (∀ a,Gval_d M Q L Q G a (e.map a))∧
      ∃ h,Qval_d M Q L Q G τ h∧VpBranchDeck ZE (e.map w) (e.map Ω) (e.map Y) (e.map F) (e.map T) (e.map S) (e.map μ) h := by
  let a:Fin 7→M.Domain:=fun i=>[μ,S,T,F,Y,Ω,w].get i
  have ck i:∃ c,Check_d M b (a i) c∧Name_d M Q c:=by
    obtain ⟨c,cc,nc,_⟩:=zf_check_l M Z bp (a i)
    exact ⟨c,cc,nc⟩
  let c i:=Classical.choose (ck i)
  let ρ:Env M 7:=⟨c,fun _=>b⟩
  have cn i:Name_d M Q (ρ.bound i):=(Classical.choose_spec (ck i)).2
  obtain ⟨τ,nt,_,max⟩:=maximum_l O CZ vpBranchDeckSchema ρ cn
  obtain ⟨P,pP⟩:=ZF.exists_cartesianProduct Z J μ w
  obtain ⟨id,idI⟩:=ZF.exists_inclusionInjection Z J (fun _ (h:M.mem _ μ)=>h)
  have bound:=ZF.infinite_product_l J Z hw inf ⟨id,idI⟩ inf.2 pP
  obtain ⟨j,ji⟩:=bound
  refine ⟨τ,nt,?_⟩
  intro G gen bg E ZE
  let KE:=ZF.modelsKP ZE
  let I:=kp_pair_l KE
  let CE:=preserves_zfc_l O CZ gen
  obtain ⟨e,gr,R',real,small⟩:=vp_pool_stage_reals_small Z O gen bg hw dprod pool sz inf.1.1
  have ground x:Gval_d M Q L Q G x (e.map x):=by
    obtain ⟨t,ct,nt,_⟩:=zf_check_l M Z bp x
    obtain ⟨v,tv⟩:=name_value_l (R:=L) (z:=Q) (U:=G) nt
    exact (gr x v ⟨b,t,bg,ct,tv⟩).symm ▸ ⟨b,t,bg,ct,tv⟩
  have cov:=force_cover_of_complement Z O ((qComplements_iff Q L w Y F T S).mp comp)
  have actual:=Cr_force_cover_d.truth_l CZ cov O gen e.map ground
  have prodE:=image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full prod
  have pPE:=image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full pP
  have jiE:=image_injection_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full ji
  obtain ⟨Rω,pr⟩:=ZF.exists_cartesianProduct ZE I R' (e.map w)
  obtain ⟨k,ki⟩:=small
  obtain ⟨r,ri⟩:=ZF.exists_inclusionInjection ZE I (fun _ (h:E.mem _ (e.map w))=>h)
  obtain ⟨f,fi⟩:=ZF.exists_cartesianProductInjection ZE I pr pPE ki ri
  have szE:=ZF.exists_compositionInjection ZE I fi jiE
  obtain ⟨h,deck⟩:=vp_branch_deck_exists ZE CE real prodE (fun x xr=>by
    rcases actual x (fn0_of_function_l KE ((real.2 x).mp xr)) with ⟨b,bf,br,bx⟩|⟨b,bf,br,bx⟩
    · exact ⟨b,fn0_of_function_l KE bf,.inl br,bx⟩
    · exact ⟨b,fn0_of_function_l KE bf,.inr br,bx⟩) pr szE
  let η:Env E 7:=⟨fun i=>e.map (a i),fun _=>e.map b⟩
  have vals i:Qval_d M Q L Q G (ρ.bound i) (η.bound i):=by
    change Qval_d M Q L Q G (c i) (e.map (a i))
    obtain ⟨v,vv⟩:=name_value_l (R:=L) (z:=Q) (U:=G) (cn i)
    exact (gr (a i) v ⟨b,c i,bg,(Classical.choose_spec (ck i)).1,vv⟩).symm ▸ vv
  have truth:Formula.satisfies η (.existsE vpBranchDeckSchema.code.erase):=by
    rw [Formula.satisfies_exists_iff]
    exact ⟨h,(vp_branch_deck_schema_read ZE η h).mpr deck⟩
  obtain ⟨p,pg,pf⟩:=(forcing_closed_truth_l Z O gen (.existsE vpBranchDeckSchema.code.erase)
    (by simpa only [Definitional.Formula.FreeClosed] using vpBranchDeckSchema.code.closed) ρ η vals).mpr truth
  obtain ⟨h',hv⟩:=name_value_l (R:=L) (z:=Q) (U:=G) nt
  have values i:Qval_d M Q L Q G ((ρ.push τ).bound i) ((η.push h').bound i):=Fin.cases hv vals i
  have forced:Forces_d M Q L Q vpBranchDeckSchema.code.erase (ρ.push τ) p:=(max p (gen.proper p pg).1 (gen.proper p pg).2).mp pf
  have new:vpBranchDeckSchema.denote η h':=(forcing_closed_truth_l Z O gen vpBranchDeckSchema.code.erase
    vpBranchDeckSchema.code.closed (ρ.push τ) (η.push h') values).mp ⟨p,pg,forced⟩
  exact ⟨e,ground,h',hv,(vp_branch_deck_schema_read ZE η h').mp new⟩

#print axioms vp_branch_deck_name
end UltimateL.HODSeat.RelativeDegree.Vopenka
