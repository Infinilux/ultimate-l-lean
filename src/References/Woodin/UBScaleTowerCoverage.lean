import UBScaleSupport
import UBScaleChartImage
import UBScalePairedStep

/-! Actual left and right coverage and ground-core pullback for the
countable-tower image of a measured ordinal chart. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P R b : M.Domain} {J : M.Domain → Prop}
    (hw : M.IsOmega w) (woodin : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I w V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P R P J)
local_alias "N" => ft_structure_l Z order gen
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order gen)
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
local_alias "O" => ct_order_l Z carrier order
local_alias "E" => extension_l M Z P R P J
local_alias "ZE" => preserves_zf_l O Z gen
local_alias "IE" => kp_pair_l (ZF.modelsKP ZE)

variable (e : CheckedMap M E) (ground : ∀ a, Gval_d M P R P J a (e.map a))
    (π : CheckedMap N E)
    (copies : ∀ p, Ct_copy_d C order gen e.map p (π.map p))
    (h : M.Domain → N.Domain) (images : ∀ a, Ft_image_d Z order gen a (h a))

include C hw woodin rank carrier order gen e ground π copies h images in
theorem tower_restriction_table (D : M.Domain) :
    ∃ H, E.IsSetFunctionFromTo IE H (e.map D) (π.map (h D)) ∧
      ∀ a, M.mem a D → Rd_entry_d (e.map a) (π.map (h a)) H := by
  have points a (ha : J a) : ∃ x, M.mem x a := by
    obtain ⟨_,_,_,_,stat⟩ := (carrier a).mp (gen.proper a ha).1 |>.1
    exact stat.2.2.1
  obtain ⟨p,hp⟩ := gen.inhabited
  obtain ⟨η,W,jW,above,reg,rW,im,DjW,pjW⟩ :=
    ct_rank_pair_cover_l C hw woodin carrier order gen (h D) (h p)
  have dW := (ft_image_member_l Z order gen points (images D) im).mp DjW
  have pW := (ft_image_member_l Z order gen points (images p) im).mp pjW
  obtain ⟨A,q,Q,L,T,c,qu,is,fw,bk⟩ :=
    ct_rank_collapse_l C hw woodin rank carrier order gen e.map e.inj e.full ground above reg rW im
  have tr := ct_image_transitive_l C hw rank carrier order gen (v_transitive_l I rW) im
  have copy r x (hr : Fe_collapse_d Z order gen e.map W q c r x) :
      Ct_copy_d C order gen e.map r x :=
    ⟨η,W,jW,A,q,Q,L,T,c,rW,im,tr,qu,is,(fun s hs => (fw s hs).imp fun _ v => v.2),bk,hr⟩
  obtain ⟨support,un⟩ := KP.exists_union (ZF.modelsKP Z) p
  have lim := reg.hasCofinalSequence
  obtain ⟨G,lim'⟩ := lim
  obtain ⟨H,hh,read⟩ := ct_constant_table_l C order gen e.map ZE e.inj e.full
    lim'.isLimitOrdinal rW dW pW hp un qu is
  have line a y (ay : Rd_entry_d (e.map a) y H) : y=π.map (h a) := by
    obtain ⟨s,im',col⟩ := read a y ay
    have eq := (ft_image_eq_l Z order gen points im' (images a)).mpr rfl
    exact (copy s y col).unique_l C order gen e.map ZE (eq.symm ▸ copies (h a))
  have target x y (xy : Rd_entry_d x y H) : E.mem y (π.map (h D)) := by
    obtain ⟨a,ad,rfl⟩ := (e.full D x).mp (hh.bound_l xy).1
    rw [line a y xy]
    exact π.mem.mpr ((ft_image_member_l Z order gen points (images a) (images D)).mpr ad)
  exact ⟨H,fn0_function_l (ZF.modelsKP ZE) (hh.retarget_l target),
    fun a ad => by
      obtain ⟨y,_,ay⟩ := hh.2.1 (e.map a) (e.mem.mpr ad)
      exact line a y ay ▸ ay⟩

private theorem same_rep_class {r s : Ft_rep_m I J}
    (cond : r.condition=s.condition) (graph : r.graph=s.graph) :
    ft_class_l Z order gen r=ft_class_l Z order gen s := by
  apply (ft_class_eq_l Z order gen r s).mpr
  have hs : Ft_le_d (M:=M) r.condition s.condition := by rw [←cond]; exact ft_le_refl_l r.union
  refine ⟨r.condition,r.generic,ft_le_refl_l r.union,hs,?_⟩
  intro a ar
  obtain ⟨x,ax⟩ := (r.domain a).mp ar
  exact ⟨x,x,(r.eval_at_l I Z.1 ar).mpr ax,
    (s.eval_at_l I Z.1 (cond ▸ ar)).mpr (graph ▸ ax),rfl⟩

variable (hb : J b) (ec : ∀ a t, Check_d M b a t → Qval_d M P R P J t (e.map a))

include C hw woodin rank carrier order gen e ground π copies h images hb ec in
theorem tower_left_cover {D U κ μ k θ : M.Domain} {Ustar jgraph f : E.Domain}
    (fixθ : π.map (h θ)=e.map θ)
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U)
    (complete : Ed_complete_d κ D U) (inside : M.mem μ κ)
    (small : M.IsSetInjectionFromTo I k P μ)
    (trace : ∀ B, E.mem (e.map B) Ustar ↔ M.mem B U)
    (restriction : ∀ a, M.mem a D → Rd_entry_d (e.map a) (π.map (h a)) jgraph)
    (ff : E.IsSetFunctionFromTo IE f (e.map D) (e.map θ)) :
    ∃ g : N.Domain, Fn0_d (h D) (h θ) g ∧ ModMatch (e.map θ) Ustar jgraph f (π.map g) := by
  have copyθ := fixθ ▸ copies (h θ)
  obtain ⟨p,B,S,F,hp,bU,space,fg,line⟩ :=
    tower_ground_rank_selection C hw woodin rank carrier order gen e.map e.inj e.full
      ground hb ec (images θ) copyθ ultra complete inside small ff
  obtain ⟨a,ab⟩ := ultra.2.1 B bU
  have ad := ultra.1.1 B bU a ab
  obtain ⟨z,zθ,_⟩ := ff.2.2 (e.map a) (e.mem.mpr ad)
  obtain ⟨z₀,z₀θ,eqz⟩ := (e.full θ z).mp zθ
  obtain ⟨support,un⟩ := KP.exists_union (ZF.modelsKP Z) p
  obtain ⟨g,gg,read⟩ := tower_common_support_assembly C hw rank carrier order gen hp un
    (ultra.1.1 B bU) space fg z₀θ
  refine ⟨g,gg (h D) (h θ) (images D) (images θ),e.map B,(trace B).mpr bU,?_⟩
  intro i ib
  obtain ⟨a,ab,rfl⟩ := (e.full B i).mp ib
  obtain ⟨v,_,av⟩ := fg.2.2 a ab
  obtain ⟨r,rp,rv,x,ax,cx⟩ := line a v av
  obtain ⟨s,sp,sv,sg⟩ := read a v av (h a) (images a)
  have eq := same_rep_class C order gen (rp.trans sp.symm) (rv.trans sv.symm)
  have label := (cx.unique_l C order gen e.map ZE (copies (ft_class_l Z order gen r))).trans (congrArg π.map eq)
  exact ⟨π.map (h a),x,restriction a (ultra.1.1 B bU a ab),
      ff.output_mem_of_pairMember ax,ax,label.symm ▸
        (checked_rd_iff ZN ZE π (h a) (ft_class_l Z order gen s) g).mp sg⟩

include C hw rank carrier order gen e π h in
theorem tower_right_cover {D θ : M.Domain} {Ustar jgraph : E.Domain} {g : N.Domain}
    (fixθ : π.map (h θ)=e.map θ)
    (top : E.mem (e.map D) Ustar)
    (jg : E.IsSetFunctionFromTo IE jgraph (e.map D) (π.map (h D)))
    (gg : Fn0_d (h D) (h θ) g) :
    ∃ f : E.Domain, E.IsSetFunctionFromTo IE f (e.map D) (e.map θ) ∧
      ModMatch (e.map θ) Ustar jgraph f (π.map g) := by
  have ze : E.Models ZF := ZE
  have g' := checked_function ZN ZE π (fn0_function_l (ZF.modelsKP ZN) gg)
  let X := e.map D
  let Y := e.map θ
  let H := π.map g
  obtainₛ (point) f,ff,read := ⟪a ∈ X ↦ x ∈ Y |
    ∃ y, rd_entry0_sat_l(a,y,jgraph) ∧ rd_entry0_sat_l(y,x,H)⟫ using IE
  case value =>
    intro a ad
    obtain ⟨y,yd,ay⟩ := jg.2.2 a ad
    obtain ⟨x,xt,yx⟩ := g'.2.2 y yd
    refine ⟨x,(show E.mem x (e.map θ) from fixθ ▸ xt),⟨y,ay,yx⟩,?_⟩
    rintro x' ⟨y',ay',yx'⟩
    obtain rfl := jg.1.2 a y y' ay ay'
    exact g'.1.2 y x x' yx yx'
  refine ⟨f,ff,e.map D,top,?_⟩
  intro a ad
  obtain ⟨x,xt,ax⟩ := ff.2.2 a ad
  obtain ⟨y,ay,yx⟩ := ((read a x).mp ax).2
  exact ⟨y,x,ay,xt,ax,yx⟩

#print axioms tower_restriction_table
#print axioms same_rep_class
#print axioms tower_left_cover
#print axioms tower_right_cover
include C hw woodin rank carrier order gen e π h images in
theorem tower_ground_core {D U κ : M.Domain} {Ustar jgraph : E.Domain}
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U)
    (complete : Ed_complete_d κ D U) (δκ : M.mem δ κ) (oκ : M.IsOrdinal κ)
    (trace : ∀ A, E.mem (e.map A) Ustar ↔ M.mem A U)
    (restriction : ∀ a, M.mem a D → Rd_entry_d (e.map a) (π.map (h a)) jgraph) :
    CorePullback Ustar (π.map (h U)) jgraph := by
  have points a (ha : J a) : ∃ x, M.mem x a := by
    obtain ⟨_,_,_,_,stat⟩ := (carrier a).mp (gen.proper a ha).1 |>.1
    exact stat.2.2.1
  intro B bU
  obtain ⟨b,bu,rfl⟩ := (π.full (h U) B).mp bU
  obtain ⟨r,eq,rf⟩ := ft_image_representative_l Z order gen (images U) bu
  have rv := ((carrier r.condition).mp (gen.proper r.condition r.generic).1).1.1
  obtain ⟨v,_,hv,wδ,reg,lim,_,_⟩ := woodin
  have ew := Z.1.eq_of_same_members v w (fun a => ⟨hv.2 w hw.1 a,hw.2 v hv.1 a⟩)
  subst v
  obtain ⟨μ,μδ,k,small⟩ := ZFC.inaccessible_member_small_l C hw wδ reg lim rank rv
  obtain ⟨A,aU,all⟩ := sm_inter_l Z ultra.1.2.1 complete (oκ.transitive δ δκ μ μδ) small rf
  refine ⟨e.map A,(trace A).mpr aU,?_⟩
  intro i ia
  obtain ⟨a,aa,rfl⟩ := (e.full A i).mp ia
  have ad := ultra.1.1 A aU a aa
  obtain ⟨s,sp,sc⟩ := ft_const_on_rep_l Z r.generic r.union a
  have ha := (ft_image_eq_l Z order gen points
    (show Ft_image_d Z order gen a _ from ⟨s,sc,rfl⟩) (images a)).mpr rfl
  have hmem : Ft_mem_d I s r := by
    have sr : Ft_le_d (M:=M) r.condition s.condition := by rw [sp]; exact ft_le_refl_l r.union
    refine ⟨r.condition,r.generic,sr,ft_le_refl_l r.union,?_⟩
    intro t tp
    obtain ⟨c,_,tc⟩ := rf.2.2 t tp
    exact ⟨a,c,sc.eval_l Z sr tp,(r.eval_at_l I Z.1 tp).mpr tc,all t tp c tc a aa⟩
  have hr := (ft_class_member_l Z order gen s r).mpr hmem
  exact ⟨π.map (h a),π.mem.mpr (ha ▸ eq ▸ hr),restriction a ad⟩

#print axioms tower_ground_core

end UltimateL.HODSeat.UBScaleSource

