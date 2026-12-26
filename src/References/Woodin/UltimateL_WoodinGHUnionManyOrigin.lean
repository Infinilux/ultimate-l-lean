import UltimateL_WoodinGHUnionHodPass

/-! In a common UB seed model the obstruction holds with the very same indexing maps on all but an HOD-countable set of its HOD reals. -/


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

local_alias "H₁" => hod_model_l Z
local_alias "W₁" => ZFC.models_zf_l (hod_zfc Z)
variable (d₁ : RankCut W₁)

def GhUnionManyGaps (w R θ I f g : M.Domain) : Prop :=
  ∃ v r D : H₁.Domain, v.val = w ∧ Baire_d (kp_pair_l (ZF.modelsKP W₁)) v r ∧
    H₁.MemberSubset D r ∧ H₁.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W₁)) D v ∧
    ∀ z : H₁.Domain, H₁.mem z r → ¬ H₁.mem z D → GhIndexedGap Z w R θ I z.val f g

def GhUnionManyOrigin : Prop :=
  ∃ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ h : Nat → V.Domain, Function.Surjective h) ∧ V.SatisfiesSentence traceSentence ∧
    Ultimate (ZFC.models_zf_l C) ∧
    ∃ w R A S, Baire_d (pairs C) w R ∧ V.MemberSubset A R ∧ UniversalBaire (M:=V) w R A ∧
      ∃ t : Seed (M:=V) A R S,
      let D := ZFC.models_zf_l C
      let B := la_model_zf_l S D t.transitive
      let L := relativeModel D S
      let U := t.real D
      ∃ v θ I x f g : L.Domain, v.val = w ∧ GhIndexedGap B v U θ I x f g ∧
        GhUnionManyGaps B v U θ I f g

set_option maxHeartbeats 4600000 in
theorem gh_union_many_origin (gap : GhUnpresentedTests) : GhUnionManyOrigin := by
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
  obtain ⟨I,space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP B)) B up.1 v.val.val
  have make (y : (d.model HZ).Domain) (yp : (d.model HZ).mem y P) :
      GhIndexedGap B v.val.val U θ I y.val.val f.val.val g.val.val := by
    obtain ⟨start,none⟩ := all y yp f g idx
    have yr : L.mem y.val.val U := real_image B i.inj i.full HZ lower up
      (x:=y.val) ((read y).mp yp).1
    refine ⟨up,gh_trace_ad V C cnt u.woodins tr real sub ub t,gh_relative_dc C real sub t _ up.1,
      th,gh_union_seed_self D t sub,space,
      gh_minimum_in_of_trace C cnt u.woodins tr real sub ub t _ I up space,yr,
      hod_od_l y.val.property,high,start,?_⟩
    rintro ⟨φ,cl,Y,test,pres⟩
    exact none φ cl Y test pres
  let h := la_inner_l D t.transitive
  have ow : v.val.val.val = w :=
    KP.kp_omega_image_eq_l (ZF.modelsKP B) (ZF.modelsKP D) Subtype.val h.inj h.full up.1 real.1
  have count := gh_count_submodel (V:=V) (N:=d.model HZ) cnt (fun z => z.val.val.val)
    (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
  obtain ⟨D',dr,small,law⟩ := gh_union_rank_failure_small B d k low count uk.woodins tk read
  refine ⟨V,C,cnt,tr,u,w,R,A,S,real,sub,ub,t,v.val.val,θ,I,x.val.val,f.val.val,g.val.val,
    ow,make x xp,v.val,r.val,D',rfl,lower,dr,small,?_⟩
  intro z zr no
  obtain ⟨y,yp,rfl⟩ := (inc.full P z).mp ((law z zr).mp no)
  exact make y yp

theorem gh_union_separation_of_no_many_gaps (no : ¬ GhUnionManyOrigin) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_unpresented_tests fun bad => no (gh_union_many_origin bad)

#print axioms gh_union_many_origin
#print axioms gh_union_separation_of_no_many_gaps
end UltimateL.Intro.RankMarker
