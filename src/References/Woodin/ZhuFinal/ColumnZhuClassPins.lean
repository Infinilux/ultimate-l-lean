import ColumnZhuClassOrdinals
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 4500000

include Z ZE in
theorem zhu_class_pins {e:FullMap M E} {w R S D b C μ P L o γ Y I δ k G q U:M.Domain}{H r:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (oγ:M.IsOrdinal γ)(og:M.mem o γ)(sg:M.MemberSubset S γ)
    (space:M.IsFunctionSpace J Y R γ)(od:M.IsOrdinal δ)
    (inv:∀f,M.mem f I↔M.mem f Y∧ZhuInvariant (M:=M) b f)
    (kf:M.IsSetFunctionFromTo J k I δ)(ko:M.IsSetSurjectiveOnto J k I δ)
    (gspace:M.IsFunctionSpace J G D γ)(qf:M.IsSetFunctionFromTo J q G δ)
    (qr:∀h t a c,Rd_entry_d h a q→Rd_entry_d t c q→
      (a=c↔Rp_eq_d γ μ h t)∧(M.mem a c↔∃B,M.mem B μ∧∀d,M.mem d B→Rq_point_d γ h t d))
    (kr:∀f h a c,Rd_entry_d f a k→Rd_entry_d h c q→ZhuFactor (M:=M) b f h→a=c)
    (code:ZhuCodeImage (M:=M) b D C S I δ k U)
    (rr:E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (rd:∀n v,Rd_entry_d (e.map n) (e.map v) r↔M.mem n w∧∃p,E.mem (e.map p) H∧∀x,M.mem x p→Rd_entry_d n v x):
    ∃fS fi,FactorConst R S fS∧(∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x)∧
      ZhuClassValue Z e R S o H fS (e.map U)∧ZhuClassValue Z e R S o H fi r:=by
  obtain ⟨W,wr⟩:=KP.exists_pair K γ S
  obtain ⟨W₀,r₀⟩:=KP.exists_pair K w R
  obtain ⟨W₁,r₁⟩:=KP.exists_unionOfTwo K W W₀
  obtain ⟨η,V,lev,WV⟩:=ZF.v_cover_l J Z W₁
  have vt:=v_transitive_l J lev
  have γV:=vt W₁ WV γ ((r₁ γ).mpr (.inl ((wr γ).mpr (.inl rfl))))
  have SV:=vt W₁ WV S ((r₁ S).mpr (.inl ((wr S).mpr (.inr rfl))))
  have wV:=vt W₁ WV w ((r₁ w).mpr (.inr ((r₀ w).mpr (.inl rfl))))
  have RV:=vt W₁ WV R ((r₁ R).mpr (.inr ((r₀ R).mpr (.inr rfl))))
  have oV:=vt γ γV o og
  obtain ⟨F,X,C₀,Q,h,B,sys⟩:=zhu_system_exists Z ZE base lev oV
  have YX:=factor_ordinal_sections Z oγ (vt γ γV) sys.secs sys.car space
  obtain ⟨Qr,ordδ,rf,rs,rk,rankread⟩:=zhu_fixed_ordinal_factor Z ZE e base.data base.ul base.cone base.pc base.order base.hsub base.gen
    space oγ ⟨o,og⟩ od inv kf ko gspace qf qr kr
  obtain ⟨fS,SX,Sconst⟩:=factor_constant_section Z SV sys.secs sys.car (fun x xr T seed=>seed.contains_left Z)
  obtain ⟨fw,wX,wconst⟩:=factor_constant_section Z wV sys.secs sys.car
    (fun x xr T seed=>la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive (base.real.1.isOrdinal K))
  obtain ⟨D₀,df,dconst⟩:=factor_const_table Z (vt w wV) sys.secs sys.car
    (fun a aw x xr T seed=>la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive ((base.real.1.isOrdinal K).mem aw))
  obtain ⟨fi,iX,id⟩:=factor_identity_section Z (vt R RV) sys.secs sys.car
  obtain ⟨s,sB,sv⟩:=sys.read.total fS SX
  obtain ⟨W,WB,wv⟩:=sys.read.total fw wX
  obtain ⟨r',rB,iv⟩:=sys.read.total fi iX
  have body:=zhu_positive_body_law Z base.data base.pc base.order base.gen
  have Ssame:=zhu_factor_code_image Z ZE e base.real base.data base.ul base.cone body base.pc base.order base.gen
    sys.secs space oγ og YX sg sys.read sv Sconst ordδ rf rs rankread inv ko rk code
  subst s
  obtain ⟨Wsame,nvals⟩:=zhu_factor_omega_alignment Z ZE e base.real (base.real.1.isOrdinal K) body base.gen
    (fun f p pg cover=>zhu_generic_countable_section Z base.data base.ul base.cc base.cone base.pc base.order base.gen (f:=f) (p:=p) pg cover)
    sys.read wv wconst df dconst
  subst W
  obtain ⟨p,pg⟩:=base.gen.inhabited
  have sub p (pg:E.mem (e.map p) H):=body.sub p (base.gen.proper p pg).1
  obtain ⟨ir,idigs⟩:=zhu_factor_baire_value Z ZE e base.real base.ord body base.order base.gen sys.secs sys.car sys.trans
    (fun x xr=>by obtain ⟨Y,_,xY⟩:=sys.ff.2.2 x xr;exact ⟨Y,xY,sys.zero x Y xY⟩)
    sys.read wv wconst df dconst nvals iv pg
    (fun x y xp xy=>((id x y).mp xy).2.symm ▸ sub p pg x xp)
  have same:=zhu_factor_identity_real Z ZE e base.real body base.gen id sys.read ir idigs rr rd
  subst r'
  exact ⟨fS,fi,Sconst,id,⟨V,F,X,C₀,Q,h,B,sys,sv⟩,V,F,X,C₀,Q,h,B,sys,iv⟩

#print axioms zhu_class_pins
end UltimateL.RouteCol
