import UltimateL_WoodinGHFlatStageTranslation
import UltimateL_WoodinRemark44JensenCover
/-! One syntax of real names, independent of the chosen bounded chart.
Tag 0 denotes a name in a fixed seed chart, tag 1 the actual earlier
Jensen level with the given HC ordinal name, and tags ≥ 2 the thirteen
rudimentary operations. The least interpretation is an internal relation;
ill-formed infinite trees are not implicitly assigned a value. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

variable {B C D G H U p q x y : M.Domain}

variable (k : Rd_sym) in
set_predicate GhFlatApply / ghFlatApply_m (w R f g D t x) in M satisfies ghFlatApplyRead :=
  ⟪∃ a ∈ R, ∃ s ∈ R, ∃ b ∈ R, ∃ c ∈ R,
    GhCodePair(w,f,g,a,s,t) ∧ GhCodePair(w,f,g,b,c,s) ∧ ∃ u v r,
    rd_entry0_sat_l(a,u,D) ∧ rd_entry0_sat_l(b,v,D) ∧ rd_entry0_sat_l(c,r,D) ∧ rd_graph_sat_l[k] (u,v,r,x)⟫

set_predicate GhFlatStep / ghFlatStep_m (w R z f g S F B D p x) in M :=
  ⟪∃ i ∈ w, ∃ t ∈ R, GhOmegaRoute(w,R,f,g,z,i,p,t) ∧
    ((num0_sat_l[0] (i) ∧ rd_entry0_sat_l(t,x,F)) ∨
     (num0_sat_l[1] (i) ∧ GhJensenLeaf(w,z,f,g,S,B,t,x)) ∨
     (⋁ˡ k ∈ rd_menu_l, num0_sat_l[pc_tag_l k + 2] (i) ∧ ghFlatApplyRead[k] (w,R,f,g,D,t,x)))⟫

set_predicate GhFlatClosed / ghFlatClosed_m (w R z f g S F B C D) in M :=
  ⟪∀ p ∈ R, ∀ x ∈ C, GhFlatStep(w,R,z,f,g,S,F,B,D,p,x) → rd_entry0_sat_l(p,x,D)⟫

set_predicate GhFlatHit / ghFlatHit_m (w R z f g S F B C p x) in M :=
  ⟪p ∈ R ∧ x ∈ C ∧ ∀ D, GhFlatClosed(w,R,z,f,g,S,F,B,C,D) → rd_entry0_sat_l(p,x,D)⟫

set_predicate GhFlatTable / ghFlatTable_m (w R z f g S F B C D) in M :=
  ⟪∀ p x, rd_entry0_sat_l(p,x,D) ↔ GhFlatHit(w,R,z,f,g,S,F,B,C,p,x)⟫

def GhFlatSub (D G : M.Domain) := ∀ p x, Rd_entry_d p x D → Rd_entry_d p x G

include Z in
theorem gh_flat_table_exists (w R z f g S F B C : M.Domain) :
    ∃ D, GhFlatTable (M:=M) w R z f g S F B C D := by
  obtainₛ V,vr := ⟪R ∪ C⟫
  obtainₛ D,_rel,dr := ⟪p,x ∈ V | GhFlatHit(w,R,z,f,g,S,F,B,C,p,x)⟫ using J
  exact ⟨D,fun p x => (dr p x).trans ⟨fun h => h.2.2,
    fun h => ⟨(vr p).mpr (.inl h.1),(vr x).mpr (.inr h.2.1),h⟩⟩⟩

theorem gh_flat_step_mono {B' : M.Domain} (bb : M.MemberSubset B B') (dg : GhFlatSub (M:=M) D G)
    (st : GhFlatStep (M:=M) w R z f g S F B D p x) :
    GhFlatStep (M:=M) w R z f g S F B' G p x := by
  obtain ⟨i,iw,t,tr,tag,body⟩ := st
  refine ⟨i,iw,t,tr,tag,?_⟩
  rcases body with leaf|⟨one,a,ab,code,stage⟩|⟨k,km,nk,a,ar,s,sr,b,br,c,cr,as',bc,u,v,r,au,bv,cv,op⟩
  · exact .inl leaf
  · exact .inr (.inl ⟨one,a,bb _ ab,code,stage⟩)
  · exact .inr (.inr ⟨k,km,nk,a,ar,s,sr,b,br,c,cr,as',bc,u,v,r,dg _ _ au,dg _ _ bv,dg _ _ cv,op⟩)

theorem gh_flat_table_mono {B' : M.Domain} (bb : M.MemberSubset B B')
    (t : GhFlatTable (M:=M) w R z f g S F B C D)
    (u : GhFlatTable (M:=M) w R z f g S F B' C G) : GhFlatSub (M:=M) D G := by
  intro a b ab
  obtain ⟨ar,bc,h⟩ := (t a b).mp ab
  exact (u a b).mpr ⟨ar,bc,fun Q closed => h Q fun p pr x xc s =>
    closed p pr x xc (gh_flat_step_mono bb (fun _ _ => id) s)⟩

theorem gh_flat_table_closed (t : GhFlatTable (M:=M) w R z f g S F B C D) :
    GhFlatClosed (M:=M) w R z f g S F B C D := by
  intro a ar b bc st
  exact (t a b).mpr ⟨ar,bc,fun Q closed => closed _ ar _ bc
    (gh_flat_step_mono (fun _ => id) (fun p x px => ((t p x).mp px).2.2 Q closed) st)⟩

include Z in
theorem gh_flat_table_unfold (t : GhFlatTable (M:=M) w R z f g S F B C D) :
    ∀ p x, Rd_entry_d p x D ↔ M.mem p R ∧ M.mem x C ∧ GhFlatStep (M:=M) w R z f g S F B D p x := by
  obtainₛ V,vr := ⟪R ∪ C⟫
  obtainₛ Q,_rel,qr := ⟪p,x ∈ V | p ∈ R ∧ x ∈ C ∧ GhFlatStep(w,R,z,f,g,S,F,B,D,p,x)⟫ using J
  have sub : GhFlatSub (M:=M) Q D := by
    intro p x h
    obtain ⟨_,_,pr,xc,b⟩ := (qr p x).mp h
    exact gh_flat_table_closed t p pr x xc b
  have cl : GhFlatClosed (M:=M) w R z f g S F B C Q := fun p pr x xc b =>
    (qr p x).mpr ⟨(vr _).mpr (.inl pr),(vr _).mpr (.inr xc),pr,xc,gh_flat_step_mono (fun _ => id) sub b⟩
  exact fun p x => ⟨fun h => ((qr p x).mp (((t p x).mp h).2.2 Q cl)).2.2,
    fun ⟨pr,xc,s⟩ => gh_flat_table_closed t p pr x xc s⟩

include real idx in
set_option maxHeartbeats 2000000 in
theorem gh_flat_table_functional (ez : ∀ v, ¬ M.mem v z) (zw : M.mem z w)
    (fn : M.IsSetFunctionFromTo J F R S) (t : GhFlatTable (M:=M) w R z f g S F B C D) :
    ∀ p x y, Rd_entry_d p x D → Rd_entry_d p y D → x=y := by
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have law := gh_flat_table_unfold Z t
  obtainₛ V,vr := ⟪R ∪ C⟫
  obtainₛ Q,_rel,qr := ⟪p,x ∈ V | rd_entry0_sat_l(p,x,D) ∧
      ∀ y, rd_entry0_sat_l(p,y,D) → GhEqual(x,y)⟫ using J
  have sub : GhFlatSub (M:=M) Q D := fun p x px => ((qr p x).mp px).2.2.1
  have cl : GhFlatClosed (M:=M) w R z f g S F B C Q := by
    intro p pr x xc b
    refine (qr p x).mpr ⟨(vr _).mpr (.inl pr),(vr _).mpr (.inr xc),
      gh_flat_table_closed t p pr x xc (gh_flat_step_mono (fun _ => id) sub b),?_⟩
    intro y py
    obtain ⟨i,_,u,ur,pu,h⟩ := b
    obtain ⟨_,_,j,_,v,vr',pv,k⟩ := (law _ _).mp py
    obtain ⟨rfl,rfl⟩ := gh_omega_route_unique Z real idx ur vr' pu pv
    rcases h with ⟨t0,ux⟩|⟨t1,a,_,ua,ax⟩|⟨m,_,tm,d,dr,s,sr,e,er,h,hr,ds,eh,r1,r2,r3,d1,e2,h3,mx⟩ <;>
      rcases k with ⟨s0,uy⟩|⟨s1,b,_,ub,by'⟩|⟨n,_,sn,d',dr',s',sr',e',er',h',hr',ds',eh',q1,q2,q3,dq,eq,hq,ny⟩
    · exact fn.1.2 u x y ux uy
    · have bad := num_injective_l K t0 s1; omega
    · have bad := num_injective_l K t0 sn; omega
    · have bad := num_injective_l K t1 s0; omega
    · obtain rfl := gh_hc_leaf_unique Z real idx ez zw ua ub
      exact Relative.ja_value_unique_l S (ZF.models_kpi_l Z) ax by'
    · have bad := num_injective_l K t1 sn; omega
    · have bad := num_injective_l K tm s0; omega
    · have bad := num_injective_l K tm s1; omega
    · have ne := num_injective_l K tm sn
      obtain rfl := pc_tag_inj_l (Nat.add_right_cancel ne)
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf d dr) (rf s sr) (rf d' dr') (rf s' sr') ds ds'
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf e er) (rf h hr) (rf e' er') (rf h' hr') eh eh'
      obtain rfl := ((qr d r1).mp d1).2.2.2 _ dq
      obtain rfl := ((qr e r2).mp e2).2.2.2 _ eq
      obtain rfl := ((qr h r3).mp h3).2.2.2 _ hq
      exact rd_fun_unique_l Z.1 mx ny
  exact fun p x y px py => ((qr p x).mp (((t p x).mp px).2.2 Q cl)).2.2.2 _ py

#print axioms gh_flat_table_exists
#print axioms gh_flat_table_unfold
#print axioms gh_flat_table_functional
end UltimateL.Intro.RankMarker
