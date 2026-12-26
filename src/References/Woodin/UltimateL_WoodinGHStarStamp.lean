import UltimateL_WoodinGHCanonicalStarStages
import UltimateL_WoodinGHNativePresentedCarrier
import UltimateL_WoodinGHPresentedPairLayer
/-! One actual homogeneous full-domain diagram for T together with
every unordered pair {S,x}, x in T. Does not select separate diagrams
for the uncountably many x. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g h T S F H C : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)


set_predicate GhFixedStarStamp / ghFixedStarStamp_m (w R θ f g S F) in M using Z, J, Z.1 :=
  ⟪∃ T E P, S ∈ T ∧ GhPresented(w,R,θ,E) ∧ wc_map_sat_l(R,P,T,F) ∧
    (∀ a b, rd_entry0_sat_l(a,b,P) ↔ a ∈ R ∧ b ∈ R ∧ ∃ c ∈ E, GhCodePair(w,f,g,a,b,c)) ∧
    (∀ a b z y, rd_entry0_sat_l(a,z,F) → rd_entry0_sat_l(b,y,F) → (rd_entry0_sat_l(a,b,P) ↔ z ∈ y)) ∧
    (∀ x ∈ R, ∀ a, GhCodePair(w,f,g,x,f,a) → rd_entry0_sat_l(a,x,F))⟫

include real ad dc th idx in
set_option maxHeartbeats 1800000 in
theorem gh_actual_star_stamp_next (stamp : GhFixedStarStamp Z w R θ f g S F) (hr : M.mem h R)
    (hg : h ≠ g) (hf : h ≠ f) (fn : M.IsSetFunctionFromTo J H R C)
    (step : ∀ a z, Rd_entry_d a z H ↔ M.mem a R ∧ GhStarStep (M := M) w R f g h S F a z) :
    GhFixedStarStamp Z w R θ f g S H := by
  classical
  obtain ⟨T,E,P,st,pres,wf,rd₀,edge,anch⟩ := stamp
  have rd a b : Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c E := by
    exact (rd₀ a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)
  obtain ⟨s,sr,sS⟩ := wf.onto S st
  let rel a b := Rd_entry_d a b P
  let rule k b := GhAdjEq (M := M) R rel b s ∨ GhAdjEq (M := M) R rel b k
  have ep : GhBinaryTest Z w R θ rel := @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres rd
  have eqp : GhBinaryTest Z w R θ (GhAdjEq (M := M) R rel) := @gh_adj_eq_pointclass _ Z w R θ real ad dc th _ @ep
  have rp : GhBinaryTest Z w R θ rule := by
    obtain ⟨l,r,co⟩ := gh_coordinates Z real
    have top := gh_pc_unconditional_top Z real ad dc th
    intro A B na nb
    have one := gh_pc_ex Z real ad dc th co (body := fun x m => m=s ∧ GhAdjEq (M := M) R rel (B x) m)
      (gh_pc_and Z real ad dc th (gh_pc_const Z real ad dc th top co.2.1 s)
        (eqp (gh_real_comp Z real nb co.1) co.2.1))
    have one' := gh_pc_congr Z one (k := fun x => GhAdjEq (M := M) R rel (B x) s)
      (fun _ _ => ⟨fun ⟨_,_,e,p⟩ => e ▸ p,fun p => ⟨s,sr,rfl,p⟩⟩)
    exact gh_pc_or Z real ad dc th one' (eqp nb na)
  have make k (kr : M.mem k R) : ∃ z, ∀ x, Rd_entry_d k x F → ∀ y, M.mem y z ↔ y=S ∨ y=x := by
    obtain ⟨x,_,kx⟩ := wf.function.2.1 k kr
    obtain ⟨z,h⟩ := KP.exists_pair K S x
    exact ⟨z,fun t kt => (fn0_function_l K wf.function).1.2 k x t kx kt ▸ h⟩
  let u k := if h : M.mem k R then (make k h).choose else S
  have law k (kr : M.mem k R) x (kx : Rd_entry_d k x F) y : M.mem y (u k) ↔ y=S ∨ y=x := by
    simpa [u,kr] using (make k kr).choose_spec x kx y
  have us k (kr : M.mem k R) : M.MemberSubset (u k) T := by
    obtain ⟨x,xt,kx⟩ := wf.function.2.1 k kr
    intro y yk
    rcases (law k kr x kx y).mp yk with rfl|rfl <;> assumption
  have new' k b z (kr : M.mem k R) (bz : Rd_entry_d b z F) : rule k b ↔ M.mem z (u k) := by
    obtain ⟨x,_,kx⟩ := wf.function.2.1 k kr
    exact (or_congr (gh_adj_eq_value Z wf edge bz sS) (gh_adj_eq_value Z wf edge bz kx)).trans (law k kr x kx z).symm

  have rf k (kr : M.mem k R) := fn0_of_function_l K ((real.2 k).mp kr)
  have hfn := rf h hr
  have oldf := fn0_function_l K wf.function
  have parse a z : GhStarStep (M := M) w R f g h S F a z ↔ ∃ i : Bool, ∃ p,
      M.mem p R ∧ GhAdjRoute (M := M) w R f g h i a p ∧ GhAdjValue (M := M) F u i p z := by
    constructor
    · rintro ⟨p,pr,⟨r,rz⟩|⟨r,y,py,hz⟩⟩
      · exact ⟨false,p,pr,r,rz⟩
      · exact ⟨true,p,pr,r,Z.1.eq_of_same_members _ _ fun v => (hz v).trans (law p pr y py v).symm⟩
    · rintro ⟨i,p,pr,r,v⟩
      cases i
      · exact ⟨p,pr,Or.inl ⟨r,v⟩⟩
      · obtain ⟨y,_,py⟩ := oldf.2.2 p pr
        change z = u p at v; subst z
        exact ⟨p,pr,Or.inr ⟨r,y,py,law p pr y py⟩⟩
  have entry {i a p z} (ar : M.mem a R) (pr : M.mem p R) (route : GhAdjRoute (M := M) w R f g h i a p)
      (val : GhAdjValue (M := M) F u i p z) : Rd_entry_d a z H :=
    (step a z).mpr ⟨ar,(parse a z).mpr ⟨i,p,pr,route,val⟩⟩
  have own {i a p z} (pr : M.mem p R) (rr : GhAdjRoute (M := M) w R f g h i a p) (az : Rd_entry_d a z H) :
      GhAdjValue (M := M) F u i p z := by
    obtain ⟨j,q,qr,rq,qv⟩ := (parse a z).mp ((step a z).mp az).2
    obtain ⟨rfl,rfl⟩ := gh_route_unique Z real idx hr hg pr qr rr rq
    exact qv
  obtainₛ U,ur := ⟪z ∈ C | ∃ a ∈ R, rd_entry0_sat_l(a,z,H)⟫ using J
  have old {z} (zt : M.mem z T) : M.mem z U := by
    obtain ⟨p,pr,pz⟩ := wf.onto z zt
    obtain ⟨a,pa⟩ := gh_codePair_exists Z real.1 idx (rf p pr) hfn
    have ar := (real.2 _).mpr (fn0_function_l K pa.1)
    have e := entry (i := false) ar pr (Or.inl pa) pz
    exact (ur z).mpr ⟨fn.output_mem_of_pairMember e,a,ar,e⟩
  have tr : M.TransitiveSet U := by
    intro z zu y yz
    obtain ⟨_,a,ar,az⟩ := (ur z).mp zu
    obtain ⟨i,p,pr,r⟩ := gh_route_total (w := w) f g h ar
    have v := own pr r az
    apply old
    cases i
    · exact wf.transitive z (oldf.output_mem_of_pairMember v) y yz
    · change z=u p at v; exact us p pr y (v ▸ yz)
  have hf' : M.IsSetFunctionFromTo J H R U := ⟨fn.1,fn.2.1,fun a ar => by
    obtain ⟨z,zc,az⟩ := fn.2.2 a ar; exact ⟨z,(ur z).mpr ⟨zc,a,ar,az⟩,az⟩⟩
  have onto : M.IsSetSurjectiveOnto J H R U := fun z zu => ((ur z).mp zu).2
  obtain ⟨E',Q,_,_,code,actual,wc⟩ := gh_forward_code Z real idx tr hf' onto
  let mat := GhRoutedMatrix (M := M) w R f g h (GhAdjEdge (M := M) R rel rule)
  have pc : GhBinaryTest Z w R θ mat := @gh_routed_matrix_pointclass _ Z w R θ f g h real ad dc th idx hr _
    (fun i j => @gh_adj_edge_pc _ Z w R θ real ad dc th rel rule @ep @rp i j)
  have correct a b z y (az : Rd_entry_d a z H) (by' : Rd_entry_d b y H) : mat a b ↔ M.mem z y := by
    constructor
    · rintro ⟨i,j,p,pr,q,qr,r,s',edge'⟩
      exact (gh_adj_edge_iff Z wf edge us new' pr qr i j (own pr r az) (own qr s' by')).mp edge'
    · intro zy
      obtain ⟨i,p,pr,r⟩ := gh_route_total (w := w) f g h (fn.input_mem_of_pairMember az)
      obtain ⟨j,q,qr,s'⟩ := gh_route_total (w := w) f g h (fn.input_mem_of_pairMember by')
      exact ⟨i,j,p,pr,q,qr,r,s',(gh_adj_edge_iff Z wf edge us new' pr qr i j (own pr r az) (own qr s' by')).mpr zy⟩
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  obtain ⟨X,xp,hit⟩ := gh_pc_paired_image Z real ad dc th co (gh_pc_unconditional_top Z real ad dc th) (Q := mat) @pc f g
  refine ⟨U,X,Q,old st,xp,wc,?_,actual,?_⟩
  · intro a b
    constructor
    · intro ab
      obtain ⟨ar,br,c,pair,_⟩ := (code a b).mp ab
      obtain ⟨z,_,az⟩ := fn.2.2 a ar
      obtain ⟨y,_,by'⟩ := fn.2.2 b br
      exact ⟨ar,br,c,(hit c pair.1).mpr ⟨a,ar,b,br,pair,(correct a b z y az by').mpr ((actual a b z y az by').mp ab)⟩,pair⟩
    · rintro ⟨ar,br,c,cx,cc⟩
      obtain ⟨p,pr,q,qr,pq,r'⟩ := (hit c cc.1).mp cx
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br) (rf p pr) (rf q qr) cc pq
      obtain ⟨z,_,az⟩ := fn.2.2 a ar
      obtain ⟨y,_,by'⟩ := fn.2.2 b br
      exact (actual a b z y az by').mpr ((correct a b z y az by').mp r')
  · intro x xr a xa
    have ar := (real.2 a).mpr (fn0_function_l K xa.1)
    have free : GhFreeRoute (M := M) w R f g h a := by
      constructor
      · rintro ⟨q,qr,qc⟩; exact hf (gh_codePair_inj Z idx (rf q qr) hfn (rf x xr) idx.fst qc xa).2
      · rintro ⟨q,qr,qc⟩; exact (gh_index_distinct Z real.1 idx) (gh_codePair_inj Z idx (rf x xr) idx.fst (rf q qr) idx.snd xa qc).2
    exact entry (i := false) ar ar (Or.inr ⟨rfl,free⟩) (anch x xr a xa)

#print axioms gh_actual_star_stamp_next
end UltimateL.Intro.RankMarker
