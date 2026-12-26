import ColumnZhuBornPrefixRankReads
import ColumnZhuBornCheckedAgreement
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M Y:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
set_option maxHeartbeats 3000000

noncomputable abbrev ZhuBornModel {w lam η P R:M.Domain}{G:M.Domain→Prop}{u:FullMap M Y}{y:Y.Domain}
    (p:ZhuBornPrefixReceipt CM w lam η P R G u y):Structure.{0}:=
  extension_l M Z p.C p.S p.C (fun q=>M.mem q p.C∧G q)

abbrev ZhuBornZF {w lam η P R:M.Domain}{G:M.Domain→Prop}{u:FullMap M Y}{y:Y.Domain}
    (p:ZhuBornPrefixReceipt CM w lam η P R G u y):(ZhuBornModel CM p).Models ZF:=
  preserves_zf_l (p.stage.stage.order_l Z) Z p.g

abbrev ZhuBornZFC {w lam η P R:M.Domain}{G:M.Domain→Prop}{u:FullMap M Y}{y:Y.Domain}
    (p:ZhuBornPrefixReceipt CM w lam η P R G u y):(ZhuBornModel CM p).Models ZFC:=
  preserves_zfc_l (p.stage.stage.order_l Z) CM p.g

/-- The actual residual factor at a born-prefix receipt, on the
literal checked tail product, with exact standard Rstar alignment.
This is the concrete factor supplied by the low-slice replacement. -/
structure ZhuBornTailFactor {w lam η P R:M.Domain}{G:M.Domain→Prop}{u:FullMap M Y}{y:Y.Domain}
    (p:ZhuBornPrefixReceipt CM w lam η P R G u y)
    (η' P' L':M.Domain)(Rstar:Y.Domain) where
  r:(ZhuBornModel CM p).Domain
  rp:Rp_name_d (ZhuBornZF CM p) (p.j.map w) (p.j.map η') (p.j.map P') r
  H:(ZhuBornModel CM p).Domain→Prop
  gen:Generic_d (ZhuBornModel CM p) (p.j.map P') (p.j.map L') (p.j.map P') H
  e:FullMap (ZhuBornModel CM p) (extension_l (ZhuBornModel CM p) (ZhuBornZF CM p) (p.j.map P') (p.j.map L') (p.j.map P') H)
  eg:∀c,Gval_d (ZhuBornModel CM p) (p.j.map P') (p.j.map L') (p.j.map P') H c (e.map c)
  R0:(extension_l (ZhuBornModel CM p) (ZhuBornZF CM p) (p.j.map P') (p.j.map L') (p.j.map P') H).Domain
  rv:Qval_d (ZhuBornModel CM p) (p.j.map P') (p.j.map L') (p.j.map P') H r R0
  t:FullMap (extension_l (ZhuBornModel CM p) (ZhuBornZF CM p) (p.j.map P') (p.j.map L') (p.j.map P') H) Y
  onto:Function.Surjective t.map
  comm:∀c,t.map (e.map (p.j.map c))=u.map c
  rs:t.map R0=Rstar

/-- The exact born query real agrees under this genuine residual
factor and the original native birth map because it is a subset
of the checked natural-pair product. -/
theorem ZhuBornTailFactor.same_real (ZY:Y.Models ZF)
    {w lam η P R:M.Domain}{G:M.Domain→Prop}{u:FullMap M Y}{y:Y.Domain}
    (p:ZhuBornPrefixReceipt CM w lam η P R G u y)
    {η' P' L':M.Domain}{Rstar:Y.Domain}(f:ZhuBornTailFactor CM p η' P' L' Rstar):
    f.t.map (f.e.map p.x)=y:=by
  let N:=ZhuBornModel CM p
  let NZ:=ZhuBornZF CM p
  obtain ⟨WW,pp⟩:=ZF.exists_cartesianProduct Z (kp_pair_l (ZF.modelsKP Z)) w w
  have product:=image_product_l (hEN:=NZ.1) (hPN:=KP.exists_pair (ZF.modelsKP NZ)) p.j.map p.j.inj p.j.full pp
  have xsub:N.MemberSubset p.x (p.j.map WW):=fun b hb=>(product b).mpr (p.xr.1 b hb)
  have xy0:(f.e.composed f.t).map p.x=p.e.map p.x:=
    zhu_checked_subset_agreement ZY p.j (f.e.composed f.t) p.e (fun c=>(f.comm c).trans (p.comm c).symm) xsub
  exact xy0.trans p.xy

#print axioms ZhuBornTailFactor.same_real
end UltimateL.RouteCol
