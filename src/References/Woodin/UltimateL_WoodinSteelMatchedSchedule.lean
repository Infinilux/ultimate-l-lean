import UltimateL_WoodinSteelScheduledRestrictions
import UltimateL_CommonOuter
import UltimateL_WoodinClosureReduction
import UltimateL_PovedaWeakSealingCitation
import YesMetaZFC.Model.Forcing.Collapse.NameCode

/-! # A common collapse for the two matched extensions

The initial comparison need not be countable and its old height need not
be countable in it. Take an elementary hull containing the ranges of both
models, then force over the hull to count the old height. Both equalities
and inequalities between the two original full images are preserved. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Stationary LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u

open FirstOrderSemantics in
private theorem countableJoint {D E F : Structure.{u}} (ZF₀ : F.Models ZF)
    (a : FullMap D F) (b : FullMap E F)
    (d : ∃ l : Nat → D.Domain, Function.Surjective l)
    (e : ∃ l : Nat → E.Domain, Function.Surjective l) :
    ∃ B : Structure.{u}, B.Models ZF ∧ (∃ l : Nat → B.Domain, Function.Surjective l) ∧
      ∃ x : FullMap D B, ∃ y : FullMap E B, ∀ i j, x.map i = y.map j ↔ a.map i = b.map j := by
  obtain ⟨l,hl⟩ := d
  obtain ⟨r,hr⟩ := e
  let s : Nat → F.Domain := fun n => if n % 2 = 0 then a.map (l (n/2)) else b.map (r (n/2))
  obtain ⟨A,el,keep,enum,onto⟩ := countable_elementary_l (model_l F) s
  let B := reduct A.structure_m
  have zb : B.Models ZF := (submodel_models_l A el ZF₀.1 ZF).mpr ZF₀
  let inc : B.Domain → F.Domain := Subtype.val
  have inj : Function.Injective inc := fun _ _ h => Subtype.ext h
  have mem (x y : B.Domain) : B.mem x y ↔ F.mem (inc x) (inc y) := Iff.rfl
  obtain ⟨x,hx⟩ := factor_full inc inj mem a (fun i => by
    obtain ⟨n,rfl⟩ := hl i
    exact ⟨⟨s (2*n),keep (2*n)⟩,by simp [inc,s]⟩)
  obtain ⟨y,hy⟩ := factor_full inc inj mem b (fun j => by
    obtain ⟨n,rfl⟩ := hr j
    refine ⟨⟨s (2*n+1),keep (2*n+1)⟩,?_⟩
    change (if (2*n+1) % 2 = 0 then _ else b.map (r ((2*n+1)/2))) = b.map (r n)
    rw [ite_eq_right (by omega),show (2*n+1)/2=n by omega])
  refine ⟨B,zb,⟨enum,onto⟩,x,y,fun i j => ?_⟩
  rw [← hx,← hy]
  exact ⟨congrArg inc,fun h => inj h⟩

private theorem makeSmall {F : Structure.{u}} (ZF₀ : F.Models ZF)
    (count : ∃ l : Nat → F.Domain, Function.Surjective l)
    {w δ : F.Domain} (hw : F.IsOmega w) (wd : F.mem w δ) :
    ∃ B : Structure.{u}, ∃ z : B.Models ZF, ∃ j : FullMap F B,
      B.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP z)) (j.map δ) (j.map w) := by
  let K := ZF.modelsKP ZF₀
  obtain ⟨P,U,space,O,ord⟩ := fseq_collapse_order_l ZF₀ hw δ
  obtain ⟨o,emp,ow⟩ := hw.1.1
  have fe : Fn0_d (M:=F) o δ o := ⟨fun p hp => (emp p hp).elim,
    fun i hi => (emp i hi).elim,fun i hi => (emp i hi).elim⟩
  have op := (space o).mpr ⟨o,ow,fn0_function_l K fe⟩
  obtain ⟨enum,onto⟩ := count
  obtain ⟨G,g,gp⟩ := internal_generic_l O enum onto op (fun h => KP.mem_irrefl_d K P (h ▸ op))
  obtain ⟨j,ck,full,inj⟩ := check_map_l O ZF₀ g gp
  let z := preserves_zf_l O ZF₀ g
  have ωB := image_omega_kp_l j inj full ZF₀ (ZF.modelsKP z) hw
  have size := ZF.exists_inclusionInjection ZF₀ (kp_pair_l K) (show F.MemberSubset δ δ from fun _ h => h)
  obtain ⟨f,fn,sur⟩ := fseq_small_enumeration_l ZF₀ O hw space ord size ⟨w,wd⟩ g gp j inj full ck
  obtain ⟨v,vv,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal z
    (kp_pair_l (ZF.modelsKP z)) (ωB.isOrdinal (ZF.modelsKP z)) fn sur
  exact ⟨_,z,⟨j,inj,full⟩,v,vv⟩

variable (c : Sealing.Context.{u}) (w : Window c)
local_alias "Z" => ZFC.models_zf_l c.C
local_alias "E" => extension_l c.M Z w.P w.U w.P w.J
local_alias "ZE" => preserves_zf_l (ct_order_l Z w.carrier w.order) Z w.generic
variable (a : CountablePresentation c.C w.order w.generic)
open OrdinaryMeasures

/-- The ordinary H is a genuine generic. One common target carries both
complete R,Γ,seed images, all old ordinals, and a cofinal sequence of cuts
whose literal restricted tower filters exhaust the original generic. -/
structure SteelMatchedSchedule (R Γ : E.Domain) where
  m : Match c w a.e R Γ
  towerSeed : E.Domain
  ordinarySeed : (Collapse.extension c m.h).Domain
  seed : Seed (M:=E) Γ R towerSeed
  seedH : Seed (M:=Collapse.extension c m.h) m.ΓH m.RH ordinarySeed
  hom : ∀ A, HomStarWitness (C:=c.C) (w:=c.w) (δ:=c.δ) (e:=m.l) A ↔ (Collapse.extension c m.h).mem A m.ΓH
  chart : Structure.{u}
  model : chart.Models ZF
  l : FullMap E chart
  r : FullMap (Collapse.extension c m.h) chart
  agree : ∀ x y, l.map x = r.map y ↔ m.e.map x = m.f.map y
  commute : ∀ α, c.M.IsOrdinal α → l.map (a.e.map α) = r.map (m.l.map α)
  reals : l.map R = r.map m.RH
  families : l.map Γ = r.map m.ΓH
  seeds : l.map towerSeed = r.map ordinarySeed
  G : chart.Domain
  genericSet : ∀ x, chart.mem x G ↔ ∃ p, w.J p ∧ l.map (a.e.map p) = x
  A : chart.Domain
  η : chart.Domain
  schedule : chart.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP model)) η (l.map (a.e.map c.w)) A
  cofinal : chart.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP model)) η (l.map (a.e.map c.w)) (l.map (a.e.map c.δ))
  good : ∀ i β, Rd_entry_d i β η → ∃ k : TowerCut c w, l.map (a.e.map k.κ) = β
  cover : ∀ p, w.J p → ∃ i β, Rd_entry_d i β η ∧ ∀ k : TowerCut c w, l.map (a.e.map k.κ) = β → c.M.mem p k.Q
  restrictions : ∀ i β, Rd_entry_d i β η → ∀ k : TowerCut c w, l.map (a.e.map k.κ) = β →
    ∃ L : chart.Domain, (∀ x, chart.mem x L ↔ chart.mem x G ∧ chart.mem x (l.map (a.e.map k.Q))) ∧
      ∀ p, chart.mem (l.map (a.e.map p)) L ↔ c.M.mem p k.Q ∧ w.J p

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem steel_schedule_matched_extensions {R Γ : E.Domain} (m : Match c w a.e R Γ) :
    Nonempty (SteelMatchedSchedule c w a R Γ) := by
  obtain ⟨enum,onto⟩ := c.count
  obtain ⟨B,zb,count,t,h,compare⟩ := countableJoint m.model m.e m.f
    (extension_countable_l Z enum onto) (extension_countable_l Z enum onto)
  let base := a.e.composed t
  obtain ⟨v,hv,_,vd⟩ := c.sc.1
  have wd : c.M.mem c.w c.δ := (c.omega.eq_l Z.1 hv).symm ▸ vd
  have ωB := image_omega_kp_l base.map base.inj base.full Z (ZF.modelsKP zb) c.omega
  obtain ⟨F,z,j,small⟩ := makeSmall zb count ωB (base.mem.mpr wd)
  let l := t.composed j
  let r := h.composed j
  have align (x y) : l.map x = r.map y ↔ m.e.map x = m.f.map y :=
    (show j.map (t.map x) = j.map (h.map y) ↔ t.map x = h.map y from
      ⟨fun eq => j.inj eq,congrArg j.map⟩).trans (compare x y)
  obtain ⟨H,hits,_⟩ := w.generic.value_set_l Z (ct_order_l Z w.carrier w.order) a.e.map a.ground
  have Gmem (x) : F.mem x (l.map H) ↔ ∃ p, w.J p ∧ l.map (a.e.map p) = x := by
    rw [l.full]
    exact ⟨fun ⟨y,yy,ex⟩ => by
      obtain ⟨p,gp,rfl⟩ := (hits _).mp yy
      exact ⟨p,gp,ex⟩, fun ⟨p,gp,ex⟩ => ⟨_,(hits _).mpr ⟨p,gp,rfl⟩,ex⟩⟩
  obtain ⟨A,η,sched,cof,good,cover,restrict⟩ :=
    steel_schedule_actual_restrictions c w z (a.e.composed l) Gmem small
  obtain ⟨s,p,ps,ts⟩ := seed_exists ZE Γ R
  obtain ⟨sH,q,ph,th⟩ := seed_exists (Collapse.zf c m.h) m.ΓH m.RH
  have re := (align _ _).mpr m.reals
  have ga := (align _ _).mpr m.collections
  have sh := trace_seed_agreement ZE (Collapse.zf c m.h) z l r ga re ps ts ph th
  have num := KP.kp_omega_image_eq_l (ZF.modelsKP Z) (ZF.modelsKP (Collapse.zf c m.h))
    m.l.map m.l.inj m.l.full c.omega m.realH.1
  have ba : Baire_d (kp_pair_l (ZF.modelsKP (Collapse.zf c m.h))) (m.l.map c.w) m.RH := num.symm ▸ m.realH
  have top : TopGamma (M:=Collapse.extension c m.h) (m.l.map c.w) m.RH m.ΓH := num.symm ▸ m.gammaH
  exact ⟨⟨m,s,sH,⟨p,ps,ts⟩,⟨q,ph,th⟩,actual_hom_star_comparison c m.h m.l m.checked m.RH m.ΓH ba top,
    F,z,l,r,align,fun α ord => (align _ _).mpr (m.commute α ord),re,ga,sh,
    l.map H,Gmem,A,η,sched,cof,good,cover,restrict⟩⟩

/-- Only the previously established matching theorem of §3.7 is used.
Neither a candidate ordinary generic nor the desired common schedule is
input. No part of Woodin 4.9 or well-foundedness is a hypothesis. -/
theorem steel_scheduled_ordinary_of_matching
    (matching : ∀ (R Γ : E.Domain),
      Baire_d (kp_pair_l (ZF.modelsKP ZE)) (a.i.map (a.j c.w)) R →
      TopGamma (M:=E) (a.i.map (a.j c.w)) R Γ → Nonempty (Match c w a.e R Γ)) :
    ∃ R Γ : E.Domain, Baire_d (kp_pair_l (ZF.modelsKP ZE)) (a.i.map (a.j c.w)) R ∧
      TopGamma (M:=E) (a.i.map (a.j c.w)) R Γ ∧ Nonempty (SteelMatchedSchedule c w a R Γ) := by
  obtain ⟨R,br⟩ := baire_exists_l (pairs c.C) Z c.omega
  have rb := countable_reals c.C w.order w.generic c.omega c.woodin w.rank w.carrier a br
  obtain ⟨Γ,top⟩ := topGamma_exists ZE (a.i.map (a.j c.w)) (a.i.map (a.j R))
  obtain ⟨m⟩ := matching _ _ rb top
  exact ⟨_,Γ,rb,top,steel_schedule_matched_extensions c w a m⟩

#print axioms steel_schedule_matched_extensions
#print axioms steel_scheduled_ordinary_of_matching
end UltimateL.Intro.WeakCollapse
