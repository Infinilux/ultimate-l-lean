import UBScaleAssembly
import YesMetaZFC.Model.Forcing.Ground.SmallMeasureRepresentatives
import YesMetaZFC.SetTheory.Stationary.SingleTowerConstants

/-! Actual measure-one uniformization of the representative support.
All selected representative graphs remain ground functions. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate SupportFiber / supportFiber_m (F θ p a) in M :=
  ⟪∃ g, rd_entry0_sat_l(a,g,F) ∧ fn0_sat_l(p,θ,g)⟫

private set_predicate AvoidFiber / avoidFiber_m (A F θ p B) in M :=
  ⟪∀ a ∈ B, a ∈ A → ¬ SupportFiber(F,θ,p,a)⟫

include C in
theorem small_support_ground_family {D U κ P μ k A F Q θ : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ := M) D U)
    (complete : Ed_complete_d κ D U) (inside : M.mem μ κ)
    (small : M.IsSetInjectionFromTo I k P μ)
    (aU : M.mem A U) (ff : M.IsSetFunctionFromTo I F D Q)
    (valid : ∀ a, M.mem a A → ∃ p, M.mem p P ∧ SupportFiber F θ p a) :
    ∃ p B S H, M.mem p P ∧ M.mem B U ∧ M.MemberSubset B A ∧
      M.IsFunctionSpace I S p θ ∧ M.IsSetFunctionFromTo I H B S ∧
      ∀ a g, Rd_entry_d a g H → Rd_entry_d a g F := by
  classical
  let kp := ZF.modelsKP Z
  have large : ∃ p B, M.mem p P ∧ M.mem B U ∧ M.MemberSubset B A ∧
      ∀ a, M.mem a B → SupportFiber F θ p a := by
    apply Classical.byContradiction
    intro none
    obtain ⟨Pow,power⟩ := ZF.exists_powerSet Z D
    let ρ : Env M 3 := ⟨fun i => [θ,F,A].get i,fun _ => A⟩
    let φ : BinarySchema 3 := {code := closedₛ (avoidFiber_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
    have sat p B : φ.denote ρ p B ↔ AvoidFiber A F θ p B := readₛ avoidFiber_sat_l Z.1 ..
    obtain ⟨G,gg,law⟩ := ZFC.uniformize_formula_l I C φ ρ (X := P) (Y := U) (fun p hp => by
      let ξ : Env M 3 := ⟨fun i => [p,θ,F].get i,fun _ => A⟩
      let ψ : UnarySchema 3 := {code := closedₛ (supportFiber_m (.bound 3) (.bound 2) (.bound 1) .newest)}
      obtain ⟨B,bread⟩ := ZF.separation_exists_d Z ψ ξ A
      have read a : M.mem a B ↔ M.mem a A ∧ SupportFiber F θ p a :=
        (bread a).trans (and_congr_right fun _ => readₛ supportFiber_sat_l Z.1 ..)
      have sub : M.MemberSubset B A := fun a ha => ((read a).mp ha).1
      have nB : ¬ M.mem B U := fun h =>
        none ⟨p,B,hp,h,sub,fun a ha => ((read a).mp ha).2⟩
      obtain ⟨L,compl⟩ := KP.difference_exists_d kp B D
      rcases FilterZF.maximal_decides_d kp power ultra
          (fun a ha => ultra.1.1 A aU a (sub a ha)) compl with bu | lu
      · exact (nB bu).elim
      · refine ⟨L,lu,(sat p L).mpr ?_⟩
        intro a al aa h
        exact ((compl a).mp al).2 ((read a).mpr ⟨aa,h⟩))
    obtain ⟨L,lU,common⟩ := sm_inter_l Z ultra.1.2.1 complete inside small gg
    obtain ⟨B,bU,ba,bl⟩ := ultra.1.2.2.2 A L aU lU
    obtain ⟨a,ab⟩ := ultra.2.1 B bU
    obtain ⟨p,hp,fiber⟩ := valid a (ba a ab)
    obtain ⟨R,_,pR⟩ := gg.2.2 p hp
    exact (sat p R).mp (law p R pR) a (common p hp R pR a (bl a ab)) (ba a ab) fiber
  obtain ⟨p,B,hp,bU,sub,law⟩ := large
  obtain ⟨S,ss⟩ := ZF.exists_functionSpace Z I p θ
  obtainₛ (point) H,hf,read := ⟪a ∈ B ↦ g ∈ S | rd_entry0_sat_l(a,g,F)⟫ using I
  case value =>
    intro a ab
    obtain ⟨g,ag,fg⟩ := law a ab
    exact ⟨g,(ss g).mpr (fn0_function_l kp fg),ag,fun g' gg' => ff.1.2 a g g' ag gg'⟩
  exact ⟨p,B,S,H,hp,bU,sub,ss,hf,fun a g ag => ((read a g).mp ag).2⟩

#print axioms small_support_ground_family
section ActualSelection
variable {w δ V P R b : M.Domain} {J : M.Domain → Prop}
    (hw : M.IsOmega w) (woodin : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I w V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P R P J)
local_alias "N" => ft_structure_l Z order gen
local_alias "O" => ct_order_l Z carrier order
local_alias "E" => extension_l M Z P R P J
local_alias "ZE" => preserves_zf_l O Z gen
local_alias "IE" => kp_pair_l (ZF.modelsKP ZE)

variable (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x=y)
    (eg : ∀ a, Gval_d M P R P J a (e a))
    (hb : J b) (ec : ∀ a t, Check_d M b a t → Qval_d M P R P J t (e a))

private set_predicate RankChoice / rankChoice_m (A P θ q c f a g) in M :=
  ⟪g ∈ A ∧ (∃ p ∈ P, fn0_sat_l(p,θ,g)) ∧
    ∃ v x, rd_entry0_sat_l(g,v,q) ∧ rd_entry0_sat_l(v,x,c) ∧ rd_entry0_sat_l(a,x,f)⟫

include C hw woodin rank carrier order gen ei ef eg hb ec in
theorem tower_ground_rank_selection {D U κ μ k θ : M.Domain} {jθ : N.Domain}
    {f : E.Domain}
    (θimage : Ft_image_d Z order gen θ jθ)
    (θcopy : Ct_copy_d C order gen e jθ (e θ))
    (ultra : FilterZF.Maximal_d (ℳ := M) D U)
    (complete : Ed_complete_d κ D U) (inside : M.mem μ κ)
    (small : M.IsSetInjectionFromTo I k P μ)
    (ff : E.IsSetFunctionFromTo IE f (e D) (e θ)) :
    ∃ p B S H, J p ∧ M.mem B U ∧ M.IsFunctionSpace I S p θ ∧ M.IsSetFunctionFromTo I H B S ∧
      ∀ a g, Rd_entry_d a g H → ∃ r : Ft_rep_m I J,
        r.condition = p ∧ r.graph = g ∧ ∃ x, Rd_entry_d (e a) x f ∧
        Ct_copy_d C order gen e (ft_class_l Z order gen r) x := by
  classical
  let kp := ZF.modelsKP Z
  let ke := ZF.modelsKP ZE
  have points a (ha : J a) : ∃ x, M.mem x a := by
    obtain ⟨_,_,_,_,stat⟩ := (carrier a).mp (gen.proper a ha).1 |>.1
    exact stat.2.2.1
  have mem {a c : M.Domain} := image_member_l e ei ef (a:=a) (b:=c)
  have entry a v F := image_entry_iff_l e ei ef (KP.exists_pair kp) ZE.1 a v F
  have moved {g X Y : M.Domain} (fn : M.IsSetFunctionFromTo I g X Y) :
      E.IsSetFunctionFromTo IE (e g) (e X) (e Y) :=
    image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair ke) e ei ef fn
  obtain ⟨η,W,jW,above,reg,rW,iW,hθ,_⟩ :=
    ct_rank_pair_cover_l C hw woodin carrier order gen jθ jθ
  have θW := (ft_image_member_l Z order gen points θimage iW).mp hθ
  have sub : M.MemberSubset θ W := v_transitive_l I rW θ θW
  have tr := ct_image_transitive_l C hw rank carrier order gen (v_transitive_l I rW) iW
  obtain ⟨A,q,Q,L,T,c,qu,is,fw,bk⟩ :=
    ct_rank_collapse_l C hw woodin rank carrier order gen e ei ef eg above reg rW iW
  have copy p x (h : Fe_collapse_d Z order gen e W q c p x) :
      Ct_copy_d C order gen e p x :=
    ⟨η,W,jW,A,q,Q,L,T,c,rW,iW,tr,qu,is,(fun s hs => (fw s hs).imp fun _ v => v.2),bk,h⟩
  have ct := ct_collapse_l C order gen hw woodin rank carrier e ei ef eg
  have bounded (r : Ft_rep_m I J) (hf : M.IsSetFunctionFromTo I r.graph r.condition θ) :
      Fe_bounded_d Z W r := by
    have hA := ((carrier r.condition).mp (gen.proper r.condition r.generic).1).1.1
    obtain ⟨v,_,hv,wδ,regδ,lim,_,_⟩ := woodin
    have eq := Z.1.eq_of_same_members v w (fun a => ⟨hv.2 w hw.1 a,hw.2 v hv.1 a⟩)
    subst v
    obtain ⟨m,mδ,sm⟩ := ZFC.inaccessible_member_small_l C hw wδ regδ lim rank hA
    have mη := reg.isCardinal.1.transitive δ above m mδ
    have hAW := ZF.v_mono_l I Z rank rW (reg.isCardinal.1.transitive.memberSubset above) _ hA
    have fn := (fn0_of_function_l kp hf).mono_target_l sub
    obtain ⟨_,_,_,gr⟩ := ZF.v_small_function_l Z reg mη sm hAW rW (fn0_function_l kp fn)
    exact ⟨gr,fn⟩
  let ρ : Env E 6 := ⟨fun i => [f,c,q,e θ,e P,A].get i,fun _ => e θ⟩
  let φ : BinarySchema 6 := {code := closedₛ (rankChoice_m (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat a g : φ.denote ρ a g ↔ RankChoice A (e P) (e θ) q c f a g :=
    readₛ rankChoice_sat_l ZE.1 ..
  obtain ⟨S,ss,read⟩ := ZFC.uniformize_formula_l IE (preserves_zfc_l O C gen) φ ρ
      (X:=e D) (Y:=e W) (fun a ha => by
    obtain ⟨x,xθ,ax⟩ := ff.2.2 a ha
    obtain ⟨p,pθ,px⟩ := (ct.2.1 jθ (e θ) θcopy x).mp xθ
    obtain ⟨r,eq,rg⟩ := ft_image_representative_l Z order gen θimage pθ
    have bd := bounded r rg
    have gA := (qu.representatives _).mpr ⟨r,bd,rfl⟩
    obtain ⟨B,_,gB⟩ := qu.function.2.1 (e r.graph) gA
    obtain ⟨y,_,By⟩ := is.function.2.1 B (qu.function.bound_l gB).2
    have py := copy p y ⟨B,⟨r,bd,eq,gB⟩,By⟩
    have ex := px.unique_l C order gen e ZE py
    exact ⟨e r.graph,mem.mpr bd.1,(sat a _).mpr
      ⟨gA,⟨e r.condition,mem.mpr (gen.proper r.condition r.generic).1,
        fn0_of_function_l ke (moved rg)⟩,
        B,x,gB,ex.symm ▸ By,ax⟩⟩)
  obtain ⟨F,B0,fg,bU,agree⟩ := sm_normalize_l C O gen hb ei ef ec inside small ultra complete ss
  have good a g (aB : M.mem a B0) (ag : Rd_entry_d a g F) :
      ∃ r : Ft_rep_m I J, r.graph = g ∧ Fn0_d r.condition θ r.graph ∧
        ∃ x, Rd_entry_d (e a) x f ∧ Ct_copy_d C order gen e (ft_class_l Z order gen r) x := by
    obtain ⟨gA,⟨p,pP,pfun⟩,D',x,gD,Dx,ax⟩ :=
      (sat _ _).mp (read _ _ (agree a g aB ag))
    obtain ⟨r,bd,eq⟩ := (qu.representatives (e g)).mp gA
    have req := ei eq
    subst g
    have rg := fn0_function_l kp bd.2
    have mrg := fn0_of_function_l ke (moved rg)
    have peq := pfun.domain_eq_l ZE.1 mrg
    have fn := bd.2.retarget_l (fun a v av =>
      mem.mp (pfun.bound_l ((entry a v r.graph).mp av)).2)
    exact ⟨r,rfl,fn,x,ax,copy _ _ ⟨D',⟨r,bd,rfl,gD⟩,Dx⟩⟩
  have valid a (ab : M.mem a B0) : ∃ p, M.mem p P ∧ SupportFiber F θ p a := by
    obtain ⟨g,_,ag⟩ := fg.2.2 a (ultra.1.1 B0 bU a ab)
    obtain ⟨r,eq,fn,_⟩ := good a g ab ag
    exact ⟨r.condition,(gen.proper r.condition r.generic).1,g,ag,eq ▸ fn⟩
  obtain ⟨p,B,Q',H,hp,bU',bs,sp,hf,line⟩ :=
    small_support_ground_family C ultra complete inside small bU fg valid
  have selected a g (ag : Rd_entry_d a g H) :
      ∃ r : Ft_rep_m I J, r.condition = p ∧ r.graph = g ∧
        ∃ x, Rd_entry_d (e a) x f ∧ Ct_copy_d C order gen e (ft_class_l Z order gen r) x := by
    obtain ⟨r,eq,fn,rest⟩ := good a g (bs a (hf.input_mem_of_pairMember ag)) (line a g ag)
    have fn' := fn0_of_function_l kp ((sp g).mp (hf.output_mem_of_pairMember ag))
    exact ⟨r,fn.domain_eq_l Z.1 (eq.symm ▸ fn'),eq,rest⟩
  obtain ⟨a,ab⟩ := ultra.2.1 B bU'
  obtain ⟨g,_,ag⟩ := hf.2.2 a ab
  obtain ⟨r,eq,_,_⟩ := selected a g ag
  exact ⟨p,B,Q',H,eq ▸ r.generic,bU',sp,hf,selected⟩

#print axioms tower_ground_rank_selection
end ActualSelection

end UltimateL.HODSeat.UBScaleSource

