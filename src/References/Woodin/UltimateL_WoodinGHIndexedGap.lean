import UltimateL_WoodinGHDecoderTask

/-! A counterexample with actual indices, not just three ordinal
definable reals. This formulation keeps the Wadge minimum, real-set
generator and a positive test in the very same model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.Wadge

structure GhIndexedGap (w R θ I x f g : M.Domain) : Prop where
  real : Baire_d J w R
  ad : AD_d J
  dc : Dc_d J w
  theta : Theta J R θ
  generator : ∃ A S, M.MemberSubset A R ∧ Seed (M:=M) A R S ∧ (∀ y, La_d S y)
  finite : Fseq_space_d J w w I
  minimum : GhDegreeMinimum Z R I
  xr : M.mem x R
  od : Od_d x
  idx : Kc_index_d J w f g
  start : ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R
  miss : ¬ GhDecoderWitness Z w R θ (fun i => [x,f,g].get i)

def GhIndexedCounterexample : Prop :=
  ∃ (N : Structure.{0}) (W : N.Models ZF) (w R θ I x f g : N.Domain),
    GhIndexedGap W w R θ I x f g

set_option maxHeartbeats 2000000 in
theorem gh_indexed_counterexample_of_tests (gap : GhUnpresentedTests) : GhIndexedCounterexample := by
  obtain ⟨V,C,cnt,tr,u,w,R,Γ,A,S,real,top,ag,t,d,k,_,_,_,v,r,P,low,read,_,ne,up,θ,th,all⟩ := gap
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
  refine ⟨L,B,v.val.val,U,θ,I,x.val.val,f.val.val,g.val.val,up,
    gh_trace_ad V C cnt u.woodins tr real sub ub t,gh_relative_dc C real sub t _ up.1,th,
    ⟨a,s,fun y hy => sub y.val hy,hs,complete⟩,space,
    gh_minimum_in_of_trace C cnt u.woodins tr real sub ub t _ I up space,xr,
    hod_od_l x.val.property,high,start,?_⟩
  rintro ⟨φ,cl,Y,test,pres⟩
  exact none φ cl Y test pres

theorem gh_separation_of_no_indexed_counterexample (no : ¬ GhIndexedCounterexample) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_unpresented_tests (fun gap => no (gh_indexed_counterexample_of_tests gap))

#print axioms gh_indexed_counterexample_of_tests
#print axioms gh_separation_of_no_indexed_counterexample
end UltimateL.Intro.RankMarker
