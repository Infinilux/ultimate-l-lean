import ColumnZhuEffectiveEnum
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 4500000

theorem eff_enum_hit_delta {n}(w H h D i x:Term n):(effEnumHit_m w H h D i x).IsDelta0:=
  .conj (fn0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
theorem eff_enum_row_delta {n}(w H C h D y i x:Term n):(effEnumRow_m w H C h D y i x).IsDelta0:=
  .disj (eff_enum_hit_delta ..) (.conj (.atom ..) (.neg (.existsMem _ (eff_enum_hit_delta ..))))

include Z ZE in
theorem eff_enum_row_image {w H C h D y i x:M.Domain}:
    EffEnumRow w H C h D y i x↔EffEnumRow (e.map w) (e.map H) (e.map C)
      (e.map h) (e.map D) (e.map y) (e.map i) (e.map x):=by
  let ρ:Env M 8:=⟨fun k=>[w,H,C,h,D,y,i,x].get k,fun _=>w⟩
  exact (effEnumRow_sat_l Z.1 ρ (.bound (0:Fin 8)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((delta0_image_l e.map e.inj e.full (eff_enum_row_delta ..) ρ).trans
      (effEnumRow_sat_l ZE.1 (image_env_l e.map ρ) (.bound (0:Fin 8)) (.bound 1) (.bound 2)
        (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)))

theorem eff_enum_row_congr {w H C h D G y i x:E.Domain}
    (eq:∀u v,Rd_entry_d u v D↔Rd_entry_d u v G):
    EffEnumRow w H C h D y i x↔EffEnumRow w H C h G y i x:=by
  have hit a:EffEnumHit w H h D i a↔EffEnumHit w H h G i a:=
    and_congr Iff.rfl (exists_congr fun u=>and_congr Iff.rfl (and_congr Iff.rfl (eq u a)))
  exact or_congr (hit x) (and_congr Iff.rfl (not_congr (exists_congr fun a=>and_congr Iff.rfl (hit a))))

include Z ZE in
/-- Two true effective enumerators on the same literal H,h and generic
real coincide across arbitrary full maps, even if the outer model
has more reals/ordinals. The proof uses actual finite-code evaluation
uniqueness, not a canonical choice of a countable model or a full
constructible wellorder. -/
theorem eff_local_enum_image_eq {w H h y S C p D F:M.Domain}{S' C' p' D' F':E.Domain}
    (old:EffLocalEnum Z w H h y S C p D F)
    (new:EffLocalEnum ZE (e.map w) (e.map H) (e.map h) (e.map y) S' C' p' D' F'):
    e.map F=F':=by
  have seed:Seed (M:=E) (e.map H) (e.map y) (e.map S):=by
    obtain ⟨q,qp,tc⟩:=old.context.seed
    exact ⟨e.map q,image_pair_l e.map e.full qp,
      Tc_d.image_l (ZF.models_kpi_l Z) (ZF.models_kpi_l ZE) e.map e.inj e.full tc⟩
  have se:e.map S=S':=seed.unique ZE new.context.seed
  subst S'
  obtain ⟨ω,ow,lev⟩:=old.context.cl
  have eqω:ω=w:=(omega0_iff_l (ZF.models_kpi_l Z) old.context.hw).mp ow
  subst ω
  have levE:=vp_rud_iter_image ZE Z e lev
  obtain ⟨ω',ow',lev'⟩:=new.context.cl
  obtain rfl:ω'=e.map w:=(omega0_iff_l (ZF.models_kpi_l ZE) new.context.hw).mp ow'
  have ce:e.map C=C':=rd_iter_unique_l (ZF.models_kpi_l ZE) levE lev'
  subst C'
  have pe:e.map p=p':=ZE.1.eq_of_same_members _ _ fun a=>
    (image_pair_l e.map e.full old.pair a).trans (new.pair a).symm
  subst p'
  have law:=eff_term_unfold_image Z ZE e old.law
  have de:=eff_term_unfold_unique ZE new.context.trH law new.law
  let fi:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full old.ff
  have read i x (ix:Rd_entry_d i x (e.map F)):Rd_entry_d i x F':=by
    obtain ⟨n,a,na,rfl,rfl⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full ix
    obtain ⟨nw,row⟩:=(old.read n a).mp na
    exact (new.read (e.map n) (e.map a)).mpr ⟨e.mem.mpr nw,
      (eff_enum_row_congr de).mp ((eff_enum_row_image Z ZE e).mp row)⟩
  apply ZE.1.eq_of_same_members
  intro q
  constructor
  · intro qF
    obtain ⟨i,x,iq⟩:=fi.1.1 q qF
    obtain ⟨v,vp,vF⟩:=read i x ⟨q,iq,qF⟩
    exact JE.unique vp iq▸vF
  · intro qF
    obtain ⟨i,x,iq⟩:=new.ff.1.1 q qF
    have ix:Rd_entry_d i x F':=⟨q,iq,qF⟩
    obtain ⟨z,_,iz⟩:=fi.2.2 i (new.ff.input_mem_of_pairMember ix)
    have xz:x=z:=new.ff.1.2 i x z ix (read i z iz)
    obtain ⟨v,vp,vF⟩:=xz.symm▸iz
    exact JE.unique vp iq▸vF

#print axioms eff_enum_row_image
#print axioms eff_local_enum_image_eq
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
