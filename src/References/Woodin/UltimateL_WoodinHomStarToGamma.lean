import UltimateL_WoodinJoinedNamedProbe
import UltimateL_WoodinFixedChartProbeCover
import UltimateL_WoodinSharedCutSelection

/-! ## Wilson soundness for an actual clean birth
Select the literal product before the fine seed and use that one seed's
realization for all old comparisons and for the product-cover calculation. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel UltimateL.CoveringInternal UltimateL.Prelim
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (gen : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "CE" => preserves_zfc_l (Levy.poset Z hi) C gen
local_alias "ZE" => ZFC.models_zf_l CE
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (eg : ∀ a, Gval_d M P U P G a (e.map a))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

include hi gen eg

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem joined_probe_of_actual_birth
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (high : UnboundedInaccessibles C)
    (sc : UltimateL.Intro.SupercompactAt I δ) (hw : M.IsOmega w) (wd : M.mem w δ)
    {V : M.Domain} (rank : V_d I δ V) (s : Stage)
    (pV : M.mem s.P₀ V) (rV : M.mem s.R₀ V)
    {Ω Q F : M.Domain} {TP TN R₀ X₀ : s.model.Domain}
    (pair : GroundPair (ZFC.models_zf_l s.zfc) (s.j.map w) R₀ X₀ (s.j.map Ω) (s.j.map Q) (s.j.map F) TP TN)
    (cov : WilsonCoverBelow (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map δ) (s.j.map w)
      (s.j.map Q) (s.j.map F) TP TN)
    {B L : E.Domain} (ord : Cond_order_d E B L B) :
    JoinedProbe C e s (fun n => [s.j.map Ω,s.j.map Q,s.j.map F,TP,TN].get n) V B L := by
  obtain ⟨reg,sl,_⟩ := UltimateL.Prelim.inaccessible C sc
  have card : s.model.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map δ) := by
    obtain ⟨ν,νδ,f,hf⟩ := ZFC.inaccessible_member_small_l C hw wd reg sl rank pV
    obtain ⟨p,hp⟩ := s.gen.inhabited
    let O := Levy.poset Z s.low
    obtain ⟨j,ck,_,_⟩ := check_map_l O Z s.gen hp
    have eq : j = s.j.map := funext fun z => (gval_check_map_l O Z s.gen hp j ck z (s.j.map z)).mp (s.ground z)
    subst j
    exact (small_regular_l O C s.gen hw wd νδ ⟨f,hf⟩ hp s.j.map s.j.inj s.j.full ck reg).isCardinal
  obtainₛ extra,hextra := ⟪{V,Q}⟫
  obtain ⟨p,κ,θ,T,ok,κeq,rgT,slT,rT,κT,extraT,_,_,eight,_,native,seedData⟩ :=
    native_pair_for_actual_tail_product C hi gen e eg s count high sc hw reg.isCardinal.1 card pair cov ord extra
  have vt := v_transitive_l I rT extra extraT V ((hextra V).mpr (.inl rfl))
  have qT := v_transitive_l I rT extra extraT Q ((hextra Q).mpr (.inr rfl))
  obtain ⟨f,g,fi,gi,σ8,read8⟩ := eight
  obtain ⟨sb,su,m,j,z,seed,images,_⟩ := seedData
  let N := nu_structure_l I m.ultra.1 Z
  let CN := nu_models_zfc_l C m.ultra
  let ZN := ZFC.models_zf_l CN
  let IN := kp_pair_l (ZF.modelsKP ZN)
  obtain ⟨W,π,σ,c,cut,_,X,_,_,xRank,tX,tr,_,wX,_,nX,A,chart,real,CK,_,
    ran,_,fn,rows,fixed⟩ := fine_seed_actual_shared_interval C m high sc seed images (v_transitive_l I rT)
  have inside : M.MemberSubset T X := (v_transitive_l I xRank T tX)
  obtain ⟨nT,CD,pt,rt,wt,dt,O,h,l,i,lg,square,τ,b,reads,Rn,Xn,pairN,_,boundN⟩ := native
  let D := rt_model_l T nT
  let q : D.Domain := ⟨Q,qT⟩
  have qb : b 1 = l.map q := i.inj ((reads 1).2.2.trans (square q).symm)
  let fields : Fin 5 → _ := fun n => [b 0,l.map q,b 2,b 3,b 4].get n
  have bf : fields = b := funext (Fin.cases rfl (Fin.cases qb.symm (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (fun n => n.elim0))))))
  have names n : Qval_d D _ _ _ _ (τ n) (fields n) := bf.symm ▸ (reads n).1
  rw [qb] at pairN boundN
  have wθ := ZF.v_ordinal_height_l Z rT (hw.isOrdinal (ZF.modelsKP Z)) wt
  have jT := Elementary.rank seed.el (ZF.modelsKP Z) (ZF.modelsKP ZN) rT
  have tt := v_transitive_l IN jT
  have jw := Elementary.omega seed.el hw
  have jrg := Elementary.regular seed.el (ZF.modelsKP Z) (ZF.modelsKP ZN) rgT
  have jsl := Elementary.strongLimit seed.el (ZF.modelsKP Z) (ZF.modelsKP ZN) slT
  have nJ : Nonempty {x // N.mem x (j T)} := ⟨⟨j w,(Elementary.mem seed.el w T).mpr wt⟩⟩
  obtain ⟨_,_,mdl,good⟩ := zc_inaccessible_l CN jw ((Elementary.mem seed.el w θ).mpr wθ) jrg jsl jT
  have CJ := good.membership_l IN ZN jw mdl nJ
  let pp : Fin 3 → M.Domain := fun n => [T,A,chart].get n
  obtain ⟨dpack,_,dp⟩ := ZF.finite_params_l I Z hw pp
  obtain ⟨χ,Z₀,rgU,slU,rU,dpU⟩ := inaccessible_packet_rank C high (A:=dpack)
  have each n : M.mem (pp n) Z₀ := v_transitive_l I rU dpack dpU _ ((dp _).mpr ⟨n,rfl⟩)
  have tu : M.mem T Z₀ := each 0
  have wU := v_transitive_l I rU T tu w wt
  have wχ := ZF.v_ordinal_height_l Z rU (hw.isOrdinal (ZF.modelsKP Z)) wU
  have nU : Nonempty {x // M.mem x Z₀} := ⟨⟨w,wU⟩⟩
  obtain ⟨_,_,mdlU,goodU⟩ := zc_inaccessible_l C hw wχ rgU slU rU
  have CU := goodU.membership_l I Z hw mdlU nU
  let ρ : Fin 5 → M.Domain := fun n => real.map ⟨j (τ n).val,(Elementary.mem seed.el _ _).mpr (inside _ (τ n).property)⟩
  refine ⟨fun n => (τ n).val,ρ,fun n => (reads n).2.1,?_,?_⟩
  · intro t le pt' rt' _
    exact fixed_seed_wilson_at_clean_prefixes seed cut sc rank vt nT nJ nX nU CD CJ (ZFC.models_zf_l CK)
      (ZFC.models_zf_l CU) e s hw wd wθ wχ rT rgT slT rU rgU slU tu inside tt tr
      ((Elementary.mem seed.el T X).mpr tX) wX real fixed (each 1) (each 2) ran fn rows
      pV rV dt O h l lg pairN boundN τ names t le pt' rt'
  · let d : D.Domain := ⟨δ,dt⟩
    have ic : s.model.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (i.map (l.map d)) := by
      rw [square]
      exact card
    have nc := KP.kp_cardinal_reflect_l (ZF.modelsKP (preserves_zf_l O (ZFC.models_zf_l CD) h))
      (ZF.modelsKP (ZFC.models_zf_l s.zfc)) i.map i.inj i.full ic
    obtain ⟨z,rz,covz⟩ := actual_probe_cover_by_exact_raised_names e s seed cut nT nJ nX CD CJ sc rank
      rT rgT.isLimitOrdinal slT vt hw wd wt dt tt tr ((Elementary.mem seed.el T X).mpr tX) wX real fixed
      pV rV O h l lg p ok κT κeq fi gi σ8 read8 count fields τ names pairN boundN nc
    exact ⟨z,rz,force_cover_of_complement ZE ord covz⟩

/-- From the plain Wilson witness: for each actual forcing in the full
collapse, a single seed yields old signs and a literal forced cover. -/
theorem mem_gamma_of_hom_star
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d I)
    (sc : UltimateL.Intro.SupercompactAt I δ) (hw : M.IsOmega w) (wd : M.mem w δ)
    {A R Γ : E.Domain} (baire : Baire_d J (e.map w) R) (top : TopGamma (M:=E) (e.map w) R Γ)
    (hom : HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A) : E.mem A Γ := by
  obtain ⟨reg,sl,_⟩ := UltimateL.Prelim.inaccessible C sc
  obtain ⟨V,rank⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  have high : UnboundedInaccessibles C := by
    intro α oα
    obtain ⟨Δ,ad,wood⟩ := pc α oα
    obtain ⟨θ,at',_,_,r,t⟩ := woodin_inaccessible_above_l I C hw wood ad
    exact ⟨θ,at',r,t⟩
  refine (top A).mpr ⟨hom_star_subset_baire C hi gen e baire hom,?_⟩
  obtain ⟨Ω,Q,F,_,_,_,s,pV,rV,live,TP,TN,R₀,X,pair,bc,old⟩ :=
    clean_birth_of_hom_star C hi gen e eg hw wd reg sl rank hom
  apply tree_top ZE CE baire
  intro B L ord
  let v : Fin 5 → s.model.Domain := fun n => [s.j.map Ω,s.j.map Q,s.j.map F,TP,TN].get n
  have loc := joined_probe_of_actual_birth C hi gen e eg count high sc hw wd rank s pV rV pair bc ord
  obtain ⟨b,packet,signs,cover⟩ := joined_probe_signed_fields C hi gen e eg s live hw wd reg sl rank v
    (A:=A) (by
      intro x fx
      change (Tp_projection_d J (e.map w) (e.map w) (s.i.map (s.j.map Q)) (s.i.map (s.j.map F))
        (s.i.map TP) x ↔ E.mem x A) ∧ (Tp_projection_d J (e.map w) (e.map w) (s.i.map (s.j.map Q))
        (s.i.map (s.j.map F)) (s.i.map TN) x ↔ ¬ E.mem x A)
      simpa only [s.square] using old x fx) loc
  obtain ⟨f,onto⟩ := count
  exact ordinal_pair_of_wilson_probe CE (extension_countable_l (B:=P) (R:=U) (z:=P) (G:=G) Z f onto)
    baire.1 ord b packet signs cover

#print axioms joined_probe_of_actual_birth
#print axioms mem_gamma_of_hom_star
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
