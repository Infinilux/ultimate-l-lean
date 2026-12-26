import ColumnZhuNestedCollapse
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4200000

structure ZhuClassBase (e:FullMap M E) (w R S D b C μ P L o:M.Domain) (H:E.Domain):Prop where
  real:Baire_d J w R
  dc:Dc_d J w
  data:ZhuDegreeData Z R D b C
  ul:Maximal_d (ℳ:=M) D μ
  cc:Cc_d w D μ
  cone:ZhuConeMeasure (M:=M) D C μ
  ord:∀a,M.mem a S→M.IsOrdinal a
  oe:∀a,¬M.mem a o
  pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p
  order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q
  hsub:E.MemberSubset H (e.map P)
  gen:Generic_d M P L P (fun p=>E.mem (e.map p) H)

def ZhuSection (R S f:M.Domain):Prop:=
  ∃V,Fn0_d R V f∧∀x y,Rd_entry_d x y f→∃T,Seed (M:=M) S x T∧La_d T y

structure ZhuSystem (e:FullMap M E) (R S o V F X C:M.Domain)(H Q h B:E.Domain):Prop where
  vt:M.TransitiveSet V
  ov:M.mem o V
  ff:M.IsSetFunctionFromTo J F R C
  secs:RelSectionSet R F V X
  car:∀x Y,Rd_entry_d x Y F→BoundFactorCarrier (M:=M) S x V Y
  trans:∀x Y,Rd_entry_d x Y F→M.TransitiveSet Y
  zero:∀x Y,Rd_entry_d x Y F→M.mem o Y
  read:FactorCollapseRead e X H Q h B

def ZhuClassValue (e:FullMap M E) (R S o:M.Domain)(H:E.Domain)(f:M.Domain)(a:E.Domain):Prop:=
  ∃V F X C Q h B,ZhuSystem Z e R S o V F X C H Q h B∧FactorValue e Q h f a

include Z in
theorem zhu_section_in_system {e:FullMap M E} {R S o V V₀ F X C f:M.Domain}{H Q h B:E.Domain}
    (sys:ZhuSystem Z e R S o V F X C H Q h B)
    (fn:Fn0_d R V₀ f) (sub:M.MemberSubset V₀ V)
    (loc:∀x y,Rd_entry_d x y f→∃T,Seed (M:=M) S x T∧La_d T y):M.mem f X:=by
  refine (sys.secs f).mpr ⟨⟨?_,?_⟩,?_⟩
  · intro z zf
    obtain ⟨x,xr,y,yv,p,q,px,qxy,pz⟩:=fn.1 z zf
    exact ⟨x,xr,y,sub y yv,p,q,px,qxy,pz⟩
  · refine ⟨?_,?_⟩
    · intro x xr
      obtain ⟨y,yv,xy⟩:=fn.2.1 x xr
      exact ⟨y,sub y yv,xy⟩
    · intro x xr y yv z zv xy xz
      exact (fn0_function_l K fn).1.2 x y z xy xz
  · intro x Y y xy xy'
    obtain ⟨T,⟨p,pair,tc⟩,la⟩:=loc x y xy'
    exact (sys.car x Y xy y).mpr ⟨sub y (fn.bound_l xy').2,p,T,pair,tc,la⟩

include Z in
theorem zhu_class_value_section {e:FullMap M E} {R S o f:M.Domain}{H a:E.Domain}
    (v:ZhuClassValue Z e R S o H f a):ZhuSection R S f:=by
  obtain ⟨V,F,X,C,Q,h,B,sys,fa⟩:=v
  obtain ⟨fn,loc⟩:=(sys.secs f).mp (sys.read.bounds f a fa).1
  refine ⟨V,fn,fun x y xy=>?_⟩
  obtain ⟨Y,_,xY⟩:=sys.ff.2.2 x (fn.bound_l xy).1
  obtain ⟨_,p,T,pair,tc,la⟩:=(sys.car x Y xY y).mp (loc x Y y xY xy)
  exact ⟨T,⟨p,pair,tc⟩,la⟩

include Z ZE in
theorem zhu_system_exists {e:FullMap M E} {w R S D b C μ P L o η V:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H) (lev:V_d J η V) (ov:M.mem o V):
    ∃F X C Q h B,ZhuSystem Z e R S o V F X C H Q h B:=by
  have vt:=v_transitive_l J lev
  have neη:∃a,M.mem a η:=Classical.byContradiction fun h=>v_empty_l J (fun y hy=>h ⟨y,hy⟩) lev o ov
  obtain ⟨B,F,X,pw,ff,secs,car,tr⟩:=bound_factor_carriers Z (R:=R) (S:=S) vt
  have zero x Y (xy:Rd_entry_d x Y F):M.mem o Y:=by
    obtain ⟨T,p,pair,tc⟩:=seed_exists Z S x
    exact (car x Y xy o).mpr ⟨ov,p,T,pair,tc,
      la_ordinal_l T (ZF.models_kpi_l Z) tc.1 (Structure.IsOrdinal.of_no_members base.oe)⟩
  have ffam x (xr:M.mem x R):∃Y,Rd_entry_d x Y F∧M.mem o Y:=by
    obtain ⟨Y,_,xy⟩:=ff.2.2 x xr
    exact ⟨Y,xy,zero x Y xy⟩
  obtain ⟨f,fx,fc⟩:=factor_constant_section Z ov secs car
    (fun x xr T seed=>la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive (Structure.IsOrdinal.of_no_members base.oe))
  obtain ⟨Q,C,T,B',h,quo,iso⟩:=zhu_positive_factor_actual_collapse Z ZE e base.real base.dc base.data base.ul base.cc base.cone base.ord lev neη
    base.pc base.order base.hsub base.gen secs car tr ffam ⟨f,fx⟩
  exact ⟨F,X,B,Q,h,B',vt,ov,ff,secs,car,tr,zero,factor_collapse_read ZE e quo iso⟩

include Z ZE in
theorem zhu_class_value_exists {e:FullMap M E} {w R S D b C μ P L o f:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H) (sec:ZhuSection R S f):
    ∃a,ZhuClassValue Z e R S o H f a:=by
  obtain ⟨V,fn,loc⟩:=sec
  obtain ⟨V₁,pr⟩:=KP.exists_pair K V o
  obtain ⟨η,V',lev,vr⟩:=ZF.v_cover_l J Z V₁
  have vt:=v_transitive_l J lev
  have vv:=vt V₁ vr V ((pr V).mpr (.inl rfl))
  have ov:=vt V₁ vr o ((pr o).mpr (.inr rfl))
  obtain ⟨F,X,C,Q,h,B,sys⟩:=zhu_system_exists Z ZE base lev ov
  have fx:=zhu_section_in_system Z sys fn (vt V vv) loc
  obtain ⟨a,aB,fa⟩:=sys.read.total f fx
  exact ⟨a,V',F,X,C,Q,h,B,sys,fa⟩

#print axioms zhu_section_in_system
#print axioms zhu_class_value_section
#print axioms zhu_system_exists
#print axioms zhu_class_value_exists
end UltimateL.RouteCol
