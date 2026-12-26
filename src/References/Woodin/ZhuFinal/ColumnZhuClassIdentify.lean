import ColumnZhuClassSeedAll
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z ZE in
/-- Full actual Zhu p.5 class identification. All class-product values
are actual sets of E with a set-sized true factor collapse certificate;
their literal union is precisely the same relative constructible model.
The ordinal coverage condition is the ordinary checked-ordinal law of
genuine set forcing, not well-foundedness of the source externally. -/
theorem zhu_class_identify {e:FullMap M E} {w R S D b C μ P L o tsec fS fi:M.Domain}{H U r T:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (frm:ZhuLocalFrame R S tsec)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧e.map a₀=a)
    (fc:FactorConst R S fS) (fic:∀x y,Rd_entry_d x y fi↔M.mem x R∧y=x)
    (cv:ZhuClassValue Z e R S o H fS U)
    (xv:ZhuClassValue Z e R S o H fi r)
    (tv:ZhuClassValue Z e R S o H tsec T):
    Seed (M:=E) U r T∧∀a,ZhuClassHas Z e R S o H a↔La_d T a:=by
  let N:=zhuClassModel Z ZE base
  let W:=zhu_class_models_zf Z ZE base frm
  let j:=zhuClassMap Z ZE base
  obtain ⟨s,y,t,sp,yr,tt,st,alive⟩:=zhu_class_seed_all Z ZE base frm fc fic cv xv tv
  have seed:Seed (M:=E) U r T:=by
    obtain ⟨p,pp,tc⟩:=st
    have h:Seed (M:=E) s.val y.val t.val:=⟨p.val,image_pair_l j.map j.full pp,
      Tc_d.image_l (ZF.models_kpi_l W) (ZF.models_kpi_l ZE) j.map j.inj j.full tc⟩
    simpa only [sp,yr,tt] using h
  refine ⟨seed,fun a=>⟨?_,?_⟩⟩
  · intro ah
    let a':N.Domain:=⟨a,ah⟩
    have h:La_d t.val a:=vp_la_image W ZE j (S:=t) (x:=a') (alive a')
    simpa only [tt] using h
  · intro la
    obtain ⟨α,Y,lev,aY⟩:=la
    let α':N.Domain:=⟨α,zhu_class_all_ordinals Z ZE base all α lev.1⟩
    obtain ⟨Y',jY'⟩:=ja_value_exists_l t (ZF.models_kpi_l W) α'
    have img0:Relative.Ja_value_d (M:=E) t.val α Y'.val:=
      ja_value_image_l (M:=N) (N:=E) j.map j.inj j.full (S:=t) (α:=α') (Y:=Y') jY'
    have img:Relative.Ja_value_d (M:=E) T α Y'.val:=by simpa only [tt] using img0
    have eq:Y'.val=Y:=ja_value_unique_l T (ZF.models_kpi_l ZE) img lev.2
    obtain ⟨f,fv⟩:=Y'.property
    exact zhu_class_transitive Z fv (eq.symm ▸ aY)

#print axioms zhu_class_identify
end UltimateL.RouteCol
