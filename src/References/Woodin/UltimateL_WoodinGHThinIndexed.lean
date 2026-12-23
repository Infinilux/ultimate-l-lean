import UltimateL_WoodinGHThinCut
import UltimateL_WoodinGHThinFailure
import UltimateL_WoodinGHIndexedGap

/-! Retain the failure set when extracting an indexed gap. This
is the point where the inner rank cut's own trace axiom and Woodins
are used a second time. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

def GhThinCounterexample : Prop :=
  ∃ (N : Structure.{0}) (Y : N.Models ZF) (w R θ I x f g : N.Domain),
    GhIndexedGap Y w R θ I x f g ∧ GhThinWide Y w R x

set_option maxHeartbeats 3600000 in
theorem gh_thin_counterexample (gap : GhUnpresentedTests) : GhThinCounterexample := by
  obtain ⟨V,C,cnt,tr,u,w,R,Γ,A,S,real,top,ag,t,d,k,_,uk,tk,v,r,P,low,read,_,ne,up,θ,th,all⟩ := gap
  let D := ZFC.models_zf_l C
  let B := la_model_zf_l S D t.transitive
  let L := relativeModel D S
  let U := t.real D
  let HZ := ZFC.models_zf_l (hod_zfc B)
  obtain ⟨sub,ub⟩ := (top A).mp ag
  obtain ⟨x,xp⟩ := ne
  obtain ⟨f,g,idx⟩ := kc_index_exists_l (ZFC.models_zf_l k) low.1
  have lower := cut_baire_up HZ d (ZFC.models_zf_l k) low
  let i := ghHodIncl B
  let inc : FullMap (d.model HZ) (hod_model_l B) := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l _ d.rank) d.ne⟩
  have mid := idx.image_l (ZFC.models_zf_l k) HZ inc.map inc.inj inc.full low.1
  have high := mid.image_l HZ B i.map i.inj i.full lower.1
  have xr : L.mem x.val.val U := real_image B i.inj i.full HZ lower up
    (x:=x.val) ((read x).mp xp).1
  let a : L.Domain := ⟨A,t.contains_left D⟩
  obtain ⟨s,hs⟩ := seed_exists B a U
  have complete : ∀ y : L.Domain, La_d s y := by
    have eqs : s.val = S := (hs.image D B (la_inner_l D t.transitive)).unique D t
    have id : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : L.Domain) := Subtype.ext eqs
    rw [id]
    exact la_model_all_l D t.transitive
  obtain ⟨I,space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP B)) B up.1 v.val.val
  obtain ⟨start,none⟩ := all x xp f g idx
  have ad := gh_trace_ad V C cnt u.woodins tr real sub ub t
  have dc := gh_relative_dc C real sub t _ up.1
  have count := gh_count_submodel (V:=V) (N:=d.model HZ) cnt (fun z => z.val.val.val)
    (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
  have elem := gh_thin_cut B d k low up ad dc
  have wide := gh_thin_failure B k count uk.woodins tk low read (ghThinCutMap B d) up elem xp
  refine ⟨L,B,v.val.val,U,θ,I,x.val.val,f.val.val,g.val.val,?_,wide⟩
  refine ⟨up,ad,dc,th,
    ⟨a,s,fun y hy => sub y.val hy,hs,complete⟩,space,
    gh_minimum_in_of_trace C cnt u.woodins tr real sub ub t _ I up space,xr,
    hod_od_l x.val.property,high,start,?_⟩
  rintro ⟨φ,cl,Y,test,pres⟩
  exact none φ cl Y test pres

theorem gh_separation_of_no_thin_counterexample (no : ¬ GhThinCounterexample) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_unpresented_tests (fun gap => no (gh_thin_counterexample gap))

#print axioms gh_thin_counterexample
#print axioms gh_separation_of_no_thin_counterexample
end UltimateL.Intro.RankMarker
