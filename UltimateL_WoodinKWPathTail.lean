import UltimateL_WoodinKWPathDensity

/-! The generic Prikry path: unique old degree at each old coordinate;
eventual membership in every old measure-one set.  All choices below
take place in the old forcing before making a single actual path set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w D U S E P O : M.Domain} (f : GhKWFrame Z w D U S E P O)
set_option maxHeartbeats 2600000
variable {G : M.Domain → Prop} (gen : Generic_d M P O P G)

def GhKWPathRow (G : M.Domain → Prop) (i d : M.Domain) : Prop :=
  ∃ p, G p ∧ ∃ t F, KPair_d M p t F ∧ Rd_entry_d i d t

include f gen

theorem gh_kw_path_domain {i d : M.Domain} (hit : GhKWPathRow (M:=M) G i d) :
    M.mem i w ∧ M.mem d D := by
  obtain ⟨p,pg,t,F,pair,id'⟩ := hit
  obtain ⟨s,ss,H,_,sq⟩ := (f.cond p).mp (gen.proper p pg).1
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair sq
  obtain ⟨n,nw,fn⟩ := (f.word _).mp ss
  exact ⟨(f.omega.isOrdinal K).transitive n nw i (fn.input_mem_of_pairMember id'),
    fn.output_mem_of_pairMember id'⟩

theorem gh_kw_path_unique {i c d : M.Domain}
    (a : GhKWPathRow (M:=M) G i c) (b : GhKWPathRow (M:=M) G i d) : c=d := by
  obtain ⟨p,pg,s,F,sp,z,zc,zs⟩ := a
  obtain ⟨q,qg,t,H,tq,y,yd,yt⟩ := b
  obtain ⟨v,vg,vp,vq⟩ := gen.directed p q pg qg
  obtain ⟨u,us,K',_,vu⟩ := (f.cond v).mp (gen.proper _ vg).1
  have su := ((gh_kw_strengthens_pair Z vu sp).mp ((f.order.2 _ _).mp vp).2.2).1.1
  have tu := ((gh_kw_strengthens_pair Z vu tq).mp ((f.order.2 _ _).mp vq).2.2).1.1
  obtain ⟨_,_,fn⟩ := (f.word _).mp us
  exact fn.1.2 i c d ⟨z,zc,su z zs⟩ ⟨y,yd,tu y yt⟩

theorem gh_kw_path_tail {B : M.Domain} (bu : M.mem B U) :
    ∃ n, M.mem n w ∧ ∀ i d, GhKWPathRow (M:=M) G i d → ¬ M.mem i n → M.mem d B := by
  obtainₛ W,read := ⟪p ∈ P | ∃ s F, kpair0_sat_l(p,s,F) ∧
    ∀ h ∈ S, ∀ C, rd_entry0_sat_l(h,C,F) → C ⊆ B⟫
  obtain ⟨b,bg⟩ := gen.inhabited
  have dense : Dense_d M P O P (fun p => M.mem p W) b := by
    intro p pb
    obtain ⟨s,ss,F,fe,pair⟩ := (f.cond p).mp pb.1
    have ff := fn0_of_function_l K ((f.upper F).mp fe)
    obtainₛ (point) V,vf,rd := ⟪h ∈ S ↦ C ∈ U | C = B⟫ using J
    have fv := fn0_of_function_l K vf
    obtain ⟨H,hf,lf,lv,_⟩ := gh_kw_row_meet Z f.filter.1 ff fv
    obtain ⟨q,sq⟩ := J.total s H
    have qp := gh_kw_pair_member Z f ss hf sq
    have below := gh_kw_below_pair Z f pair sq pb.1 qp (gh_kw_permits_refl Z _ _ _) lf
    refine ⟨q,below,(read q).mpr ⟨qp,s,H,sq,fun h hs C hc => ?_⟩⟩
    exact lv h hs C B hc ((rd h B).mpr ⟨hs,rfl⟩)
  obtain ⟨p,pg,pw⟩ := gen.meets b bg W dense
  obtain ⟨pp,s,F,pair,rows⟩ := (read p).mp pw
  obtain ⟨s',ss,F',fe,sf⟩ := (f.cond p).mp pp
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair sf
  obtain ⟨n,nw,fs⟩ := (f.word _).mp ss
  have ff := fn0_of_function_l K ((f.upper _).mp fe)
  refine ⟨n,nw,?_⟩
  rintro i d ⟨q,qg,t,H,tq,y,yd,yt⟩ ni
  obtain ⟨v,vg,vp,vq⟩ := gen.directed p q pg qg
  obtain ⟨u,us,K',_,vu⟩ := (f.cond v).mp (gen.proper _ vg).1
  have permit := ((gh_kw_strengthens_pair Z vu pair).mp ((f.order.2 _ _).mp vp).2.2).1
  have tu := ((gh_kw_strengthens_pair Z vu tq).mp ((f.order.2 _ _).mp vq).2.2).1.1
  have id' : Rd_entry_d i d u := ⟨y,yd,tu y yt⟩
  obtain ⟨m,mw,fu⟩ := (f.word _).mp us
  have inn := fu.input_mem_of_pairMember id'
  obtain ⟨h,r⟩ := ZF.exists_restriction Z J u i
  have sub := ((f.omega.isOrdinal K).mem mw).transitive.memberSubset inn
  have hs := (f.word h).mpr ⟨i,(f.omega.isOrdinal K).transitive _ mw _ inn,
    r.isSetFunctionFromTo fu sub⟩
  obtain ⟨C,_,hc⟩ := ff.2.1 h hs
  exact rows h hs C hc d (permit.2 i d id'
    (fun ⟨_,hr⟩ => ni (fs.input_mem_of_pairMember hr)) h hs r C hc)

#print axioms gh_kw_path_domain
#print axioms gh_kw_path_unique
#print axioms gh_kw_path_tail
end UltimateL.Intro.RankMarker
