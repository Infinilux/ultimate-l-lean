import UBDerivedHomBoundedBirth
import ColumnZhuStableInnerActualBit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Intro.WeakCollapse UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {W X:Structure.{0}}(CW:W.Models ZFC)(ZX:X.Models ZF)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w lam K P R:W.Domain}{f:X.Domain}(j:FullMap W X)
local notation "G" => (fun p=>X.mem (j.map p) f)
local_alias "E" => extension_l W Z P R P (fun p=>X.mem (j.map p) f)
variable (e:FullMap W E)
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 8000000

include ZX in
/-- A genuine finite list of bounded-born reals occurs in ONE
literal lower native collapse stage. No new whole-R name is used. -/
theorem zhu_bounded_real_deck (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (high:Levy Z w lam K P R)(gen:Generic_d W P R P G)
    (eg:∀a,Gval_d W P R P G a (e.map a))
    (r:FullMap E X)(rg:∀a y,Gval_d W P R P G a y→r.map y=j.map a)
    (s:Stage) {n:Nat}(v:Fin n→X.Domain)
    (real:∀i,Fn0_d (j.map w) (j.map w) (v i))
    (born:∀i,VpNativeBoundedReal Z j w lam f (v i)):
    ∃t:Stage,W.MemberSubset s.α t.α∧∀i,∃y,r.map (t.i.map y)=v i∧
      Fn0_d (t.j.map w) (t.j.map w) y:=by
  let ZE:=preserves_zf_l (Levy.poset Z high) Z gen
  obtain ⟨B,bp⟩:=ZF.exists_cartesianProduct Z I w w
  have move (u t:Stage)(sub:W.MemberSubset u.α t.α){y:u.model.Domain}
      (yr:Fn0_d (u.j.map w) (u.j.map w) y):
      ∃z:t.model.Domain,t.i.map z=u.i.map y∧Fn0_d (t.j.map w) (t.j.map w) z:=by
    obtain ⟨h,hn⟩:=same_names_between u t ol hw sub
    let ZU:=ZFC.models_zf_l u.zfc
    let ZT:=ZFC.models_zf_l t.zfc
    have prod:=image_product_l (hEN:=ZU.1) (hPN:=KP.exists_pair (ZF.modelsKP ZU)) u.j.map u.j.inj u.j.full bp
    have ys:u.model.MemberSubset y (u.j.map B):=fun a ha=>(prod a).mpr (yr.1 a ha)
    exact ⟨h.map y,maps_on_checked_subsets u t ZE h hn.1 ys,
      hn.1 w ▸ image_fn0_weak_l (ZF.modelsKP ZU) ZT.1 h.map h.inj h.full yr⟩
  induction n with
  | zero=>exact ⟨s,fun _ h=>h,fun i=>i.elim0⟩
  | succ n ih=>
    obtain ⟨u,su,ur⟩:=ih (fun i=>v i.castSucc) (fun i=>real i.castSucc) (fun i=>born i.castSucc)
    obtain ⟨a,y,ye,yr⟩:=vp_native_bound_stage_of_real CW ZX j e hw ol high gen eg r rg
      (real (Fin.last n)) (born (Fin.last n))
    by_cases ua:W.MemberSubset u.α a.α
    · refine ⟨a,fun q h=>ua q (su q h),?_⟩
      intro i
      refine Fin.lastCases ?_ (fun k=>?_) i
      · exact ⟨y,ye,yr⟩
      · obtain ⟨b,be,br⟩:=ur k
        obtain ⟨c,ce,cr⟩:=move u a ua br
        exact ⟨c,(congrArg r.map ce).trans be,cr⟩
    · have au:W.MemberSubset a.α u.α:=by
        rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ol.mem u.lt) (ol.mem a.lt) with eq|lt|gt
        · exact (ua (fun q h=>eq ▸ h)).elim
        · exact (ua ((ol.mem a.lt).transitive.memberSubset lt)).elim
        · exact (ol.mem u.lt).transitive.memberSubset gt
      obtain ⟨b,be,br⟩:=move a u au yr
      refine ⟨u,su,fun i=>Fin.lastCases ⟨b,(congrArg r.map be).trans ye,br⟩ ur i⟩

#print axioms zhu_bounded_real_deck
end UltimateL.RouteCol
