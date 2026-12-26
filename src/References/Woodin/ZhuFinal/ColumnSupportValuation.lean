import ColumnNameBisim
import YesMetaZFC.Model.Forcing.Ground.NameComparison
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem actual_support_values_cohere {P H S T R U V W F G : M.Domain}
    (_hH : M.MemberSubset H P) (ss : Supp_d M P S) (st : Supp_d M P T)
    (er : Nv_edges_d H S R) (eu : Nv_edges_d H T U)
    (vf : Wc_map_d S R V F) (vg : Wc_map_d T U W G) :
    ∀ a x y,Rd_entry_d a x F → Rd_entry_d a y G → x=y := by
  obtainₛ D,dr := ⟪a ∈ S | a ∈ T ∧ ∃ x y,rd_entry0_sat_l(a,x,F) ∧
    rd_entry0_sat_l(a,y,G) ∧ x ≠ y⟫
  have no : ∀ a,¬ M.mem a D := by
    intro a ad
    obtain ⟨b,bd,min⟩ := entry_min_l Z ⟨a,ad⟩
    obtain ⟨bs,bt,x,y,bx,by',bad⟩ := (dr b).mp bd
    apply bad
    apply Z.1.eq_of_same_members x y
    intro z
    constructor
    · intro zx
      have zv := vf.transitive x (vf.function.bound_l bx).2 z zx
      obtain ⟨u,us,ur,uz⟩ := (vf.equation b bs x (vf.function.bound_l bx).2 bx z zv).mp zx
      obtain ⟨_,_,p,ph,up⟩ := (er.read u b).mp ur
      have ut := (supp_entry_l M st bt up).1
      have uu := (eu.read u b).mpr ⟨ut,bt,p,ph,up⟩
      obtain ⟨q,qw,uq⟩ := vg.function.2.1 u ut
      have same : z=q := Classical.byContradiction (fun ne=>min u p up ((dr u).mpr ⟨us,ut,z,q,uz,uq,ne⟩))
      exact (vg.equation b bt y (vg.function.bound_l by').2 by' z (same.symm ▸ qw)).mpr ⟨u,ut,uu,same.symm ▸ uq⟩
    · intro zy
      have zw := vg.transitive y (vg.function.bound_l by').2 z zy
      obtain ⟨u,ut,uu,uz⟩ := (vg.equation b bt y (vg.function.bound_l by').2 by' z zw).mp zy
      obtain ⟨_,_,p,ph,up⟩ := (eu.read u b).mp uu
      have us := (supp_entry_l M ss bs up).1
      have ur := (er.read u b).mpr ⟨us,bs,p,ph,up⟩
      obtain ⟨q,qv,uq⟩ := vf.function.2.1 u us
      have same : q=z := Classical.byContradiction (fun ne=>min u p up ((dr u).mpr ⟨us,ut,q,z,uq,uz,ne⟩))
      exact (vf.equation b bs x (vf.function.bound_l bx).2 bx z (same ▸ qv)).mpr ⟨u,us,ur,same ▸ uq⟩
  intro a x y ax ay
  exact Classical.byContradiction fun bad=>no a ((dr a).mpr
    ⟨(vf.function.bound_l ax).1,(vg.function.bound_l ay).1,x,y,ax,ay,bad⟩)

variable {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)

include Z W in
theorem actual_support_value_quot_eq {P T b S : N.Domain} {H R V F : M.Domain}
    (O : Cond_order_d N P T b) (hH : M.MemberSubset H (e.map P))
    (gen : Generic_d N P T b (fun p=>M.mem (e.map p) H)) (supp : Supp_d N P S)
    (edges : Nv_edges_d H (e.map S) R) (val : Wc_map_d (e.map S) R V F) :
    ∀ a c x y u v,N.mem a S → N.mem c S →
      Qval_d N P T b (fun p=>M.mem (e.map p) H) a x →
      Qval_d N P T b (fun p=>M.mem (e.map p) H) c y →
      Rd_entry_d (e.map a) u F → Rd_entry_d (e.map c) v F → (u=v ↔ x=y) := by
  obtain ⟨E,ea,er⟩ := actual_name_eq_bisim W Z e O hH gen supp edges
  obtain ⟨G,ga,gr⟩ := value_eq_bisim Z val
  have same := matching_bisim_unique Z (fun a b h=>by
    obtain ⟨_,_,p,_,ep⟩ := (edges.read a b).mp h; exact ⟨p,ep⟩) ea ga
  intro a c x y u v as cs ax cy au cv
  exact (gr _ _ _ _ au cv).symm.trans ((same _ _ (e.mem.mpr as) (e.mem.mpr cs)).symm.trans
    (er a c as cs x y ax cy))
#print axioms actual_support_values_cohere
#print axioms actual_support_value_quot_eq
end UltimateL.RouteCol
