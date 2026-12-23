import UltimateL_WoodinGHUnionNativePrincipal
import UltimateL_WoodinGHUnionHODCut

/-! Keep the original elementarily equivalent HOD cut, its UB failure set, the marked element and its two indices when extracting an indexed gap. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}


def GhUnionTestOrigin : Prop :=
  ∃ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ h : Nat → V.Domain, Function.Surjective h) ∧ V.SatisfiesSentence traceSentence ∧
    Ultimate (ZFC.models_zf_l C) ∧
    ∃ w R A S, Baire_d (pairs C) w R ∧ V.MemberSubset A R ∧ UniversalBaire (M:=V) w R A ∧
      ∃ t : Seed (M:=V) A R S,
      let D := ZFC.models_zf_l C
      let B := la_model_zf_l S D t.transitive
      let HZ := ZFC.models_zf_l (hod_zfc B)
      ∃ d : RankCut HZ, ∃ k : (d.model HZ).Models ZFC,
      let L := d.model HZ
      Equiv V L ∧ Ultimate (ZFC.models_zf_l k) ∧ L.SatisfiesSentence traceSentence ∧
      ∃ v r P, Baire_d (pairs k) v r ∧ GhFailureSet k v r P ∧ UniversalBaire (M:=L) v r P ∧
        ∃ x, L.mem x P ∧ ∃ f g, Kc_index_d (pairs k) v f g ∧
          ∃ θ I, GhIndexedGap B v.val.val (t.real D) θ I x.val.val f.val.val g.val.val

set_option maxHeartbeats 3500000 in
theorem gh_union_test_origin (gap : GhUnpresentedTests) : GhUnionTestOrigin := by
  obtain ⟨V,C,cnt,tr,u,w,R,Γ,A,S,real,top,ag,t,d,k,eq,uk,tk,v,r,P,low,read,ubp,ne,up,θ,th,all⟩ := gap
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
  obtain ⟨I,space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP B)) B up.1 v.val.val
  obtain ⟨start,none⟩ := all x xp f g idx
  refine ⟨V,C,cnt,tr,u,w,R,A,S,real,sub,ub,t,d,k,eq,uk,tk,v,r,P,low,read,ubp,x,xp,f,g,idx,θ,I,up,
    gh_trace_ad V C cnt u.woodins tr real sub ub t,gh_relative_dc C real sub t _ up.1,th,
    gh_union_seed_self D t sub,space,
    gh_minimum_in_of_trace C cnt u.woodins tr real sub ub t _ I up space,xr,
    hod_od_l x.val.property,high,start,?_⟩
  rintro ⟨φ,cl,Y,test,pres⟩
  exact none φ cl Y test pres

#print axioms gh_union_test_origin
end UltimateL.Intro.RankMarker
