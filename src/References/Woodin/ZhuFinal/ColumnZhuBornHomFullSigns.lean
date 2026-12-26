import ColumnZhuSourceIso
import ColumnZhuBornLambdaHom
import UBDerivedHomStageReals
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.Sealing.Measure
variable {W X:Structure.{0}} (CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w lam K P R:W.Domain} {f:X.Domain}
variable (j:FullMap W X)
local notation "G" => (fun p=>X.mem (j.map p) f)
local_alias "E" => extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
include CW ZX in
/-- The literal full symmetric projection signs on the OLD pair,
now known at all actual Rstar reals, give the required canonical
union-of-bounded-stages signs. This uses actual ordinal-tree branch
reflection for each later stage, not just persistence of branches. -/
theorem zhu_born_hom_of_full_signs
    (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (high:Levy Z w lam K P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    {A Rstar:X.Domain}(sub:X.MemberSubset A Rstar)
    (real:∀x,X.mem x Rstar→Fn0_d (j.map w) (j.map w) x)
    (bounded:∀x,X.mem x Rstar↔VpNativeBoundedReal Z j w lam f x)
    (s:Stage){κ Y F:W.Domain}(ord:W.IsOrdinal κ)
    (pair:W.IsCartesianProduct I Y w κ)(fs:Fseq_space_d I w Y F)
    {T S:s.model.Domain}(tt:Tree_d (s.j.map F) T)(st:Tree_d (s.j.map F) S)
    (comp:∀Q L,s.model.CardinalLess (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) Q (s.j.map lam)→
      Cond_order_d s.model Q L Q→QComplements Q L (s.j.map w) (s.j.map Y) (s.j.map F) T S)
    (fullsigns:∀y:E.Domain,X.mem (r.map y) Rstar→
      let J:=kp_pair_l (ZF.modelsKP (preserves_zf_l (Levy.poset Z high) Z gen))
      (Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map F) (s.i.map T) y↔X.mem (r.map y) A)∧
      (Tp_projection_d J (e.map w) (e.map w) (e.map Y) (e.map F) (s.i.map S) y↔¬X.mem (r.map y) A)):
    VpSymmetricHomWitness CW (w:=w) (lam:=lam) j e A Rstar r:=by
  apply vp_born_pair_hom_witness CW ZX j e hw ol high gen eg r rg sub real bounded s ord pair fs tt st comp
  intro t h _ names y yf
  have b:=vp_stage_real_is_bounded CW ZX j e hw ol high gen eg r rg t yf
  have yr:X.mem (r.map (t.i.map y)) Rstar:=(bounded _).mpr b
  obtain ⟨pos,neg⟩:=fullsigns (t.i.map y) yr
  exact ⟨(projection_at_stage high gen s t h names hw pair fs tt yf).trans pos,
    (projection_at_stage high gen s t h names hw pair fs st yf).trans neg⟩

#print axioms zhu_born_hom_of_full_signs
end UltimateL.HODSeat.RelativeDegree.Vopenka
