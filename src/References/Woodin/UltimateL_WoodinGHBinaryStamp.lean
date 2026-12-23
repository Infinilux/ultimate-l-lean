import UltimateL_WoodinGHCanonicalBinaryStages
import UltimateL_WoodinGHStarStamp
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


include real ad dc th idx in
set_option maxHeartbeats 1800000 in
theorem gh_actual_binary_pair_stamp_next (stamp : GhFixedStarStamp Z w R θ f g S F) (hr : M.mem h R)
    (hg : h ≠ g) (hf : h ≠ f) (fn : M.IsSetFunctionFromTo J H R C)
    (step : ∀ a z, Rd_entry_d a z H ↔ M.mem a R ∧ GhBinaryPairStep (M := M) w R f g h F a z) :
    GhFixedStarStamp Z w R θ f g S H := by
  classical
  obtain ⟨T,E,P,st,pres,wf,rd₀,edge,anch⟩ := stamp
  have rd a b : Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c E := by
    exact (rd₀ a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)
  let rel a b := Rd_entry_d a b P
  have ep : GhBinaryTest Z w R θ rel := @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres rd
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have make (k : M.Domain) (kr : M.mem k R) : ∃ t, ∀ p q x y, M.mem p R → M.mem q R →
      GhCodePair w f g p q k → Rd_entry_d p x F → Rd_entry_d q y F → ∀ v, M.mem v t ↔ v=x ∨ v=y := by
    obtain ⟨p,q,pf,qf,code⟩ := gh_adj_unpair_real Z idx (rf k kr)
    have pr := (real.2 p).mpr (fn0_function_l K pf)
    have qr := (real.2 q).mpr (fn0_function_l K qf)
    obtain ⟨x,_,px⟩ := wf.function.2.1 p pr
    obtain ⟨y,_,qy⟩ := wf.function.2.1 q qr
    obtain ⟨t,h⟩ := KP.exists_pair K x y
    refine ⟨t,?_⟩
    intro p' q' x' y' pr' qr' code' pv' qv' v
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx pf qf (rf p' pr') (rf q' qr') code code'
    obtain rfl := (fn0_function_l K wf.function).1.2 _ _ _ px pv'
    obtain rfl := (fn0_function_l K wf.function).1.2 _ _ _ qy qv'
    exact h v
  let u (k : M.Domain) := if hk : M.mem k R then (make k hk).choose else T
  have law p q k x y (pr : M.mem p R) (qr : M.mem q R) (cc : GhCodePair w f g p q k)
      (px : Rd_entry_d p x F) (qy : Rd_entry_d q y F) v : M.mem v (u k) ↔ v=x ∨ v=y := by
    have kr := (real.2 k).mpr (fn0_function_l K cc.1)
    simpa [u,kr] using (make k kr).choose_spec p q x y pr qr cc px qy v
  have us k (kr : M.mem k R) : M.MemberSubset (u k) T := by
    obtain ⟨p,q,pf,qf,cc⟩ := gh_adj_unpair_real Z idx (rf k kr)
    have pr := (real.2 p).mpr (fn0_function_l K pf)
    have qr := (real.2 q).mpr (fn0_function_l K qf)
    obtain ⟨x,xt,px⟩ := wf.function.2.1 p pr
    obtain ⟨y,yt,qy⟩ := wf.function.2.1 q qr
    intro v vt
    rcases (law p q k x y pr qr cc px qy v).mp vt with rfl|rfl <;> assumption
  let rule := GhAdjParamPair (M := M) w R f g rel
  have new' k b y (kr : M.mem k R) (by' : Rd_entry_d b y F) : rule k b ↔ M.mem y (u k) := by
    constructor
    · rintro ⟨p,pr,q,qr,cc,he⟩
      obtain ⟨x,_,px⟩ := wf.function.2.1 p pr
      obtain ⟨z,_,qz⟩ := wf.function.2.1 q qr
      exact (law p q k x z pr qr cc px qz y).mpr
        (he.imp (gh_adj_eq_value Z wf edge by' px).mp (gh_adj_eq_value Z wf edge by' qz).mp)
    · intro yk
      obtain ⟨p,q,pf,qf,cc⟩ := gh_adj_unpair_real Z idx (rf k kr)
      have pr := (real.2 p).mpr (fn0_function_l K pf)
      have qr := (real.2 q).mpr (fn0_function_l K qf)
      obtain ⟨x,_,px⟩ := wf.function.2.1 p pr
      obtain ⟨z,_,qz⟩ := wf.function.2.1 q qr
      exact ⟨p,pr,q,qr,cc,((law p q k x z pr qr cc px qz y).mp yk).imp
        (gh_adj_eq_value Z wf edge by' px).mpr (gh_adj_eq_value Z wf edge by' qz).mpr⟩
  have rp : GhBinaryTest Z w R θ rule :=
    @gh_adj_pair_membership_pointclass _ Z w R θ real ad dc th rel @ep f g
  have hfn := rf h hr
  have oldf := fn0_function_l K wf.function
  have parse a z : GhBinaryPairStep (M := M) w R f g h F a z ↔ ∃ i : Bool, ∃ p,
      M.mem p R ∧ GhAdjRoute (M := M) w R f g h i a p ∧ GhAdjValue (M := M) F u i p z := by
    constructor
    · rintro ⟨p,pr,⟨r,rz⟩|⟨r,b,br,c,cr,bc,x,y,bx,cy,hz⟩⟩
      · exact ⟨false,p,pr,r,rz⟩
      · exact ⟨true,p,pr,r,Z.1.eq_of_same_members _ _ fun v => (hz v).trans (law b c p x y br cr bc bx cy v).symm⟩
    · rintro ⟨i,p,pr,r,v⟩
      cases i
      · exact ⟨p,pr,Or.inl ⟨r,v⟩⟩
      · obtain ⟨b,c,bf,cf,bc⟩ := gh_adj_unpair_real Z idx (rf p pr)
        have br := (real.2 b).mpr (fn0_function_l K bf)
        have cr := (real.2 c).mpr (fn0_function_l K cf)
        obtain ⟨x,_,bx⟩ := oldf.2.2 b br
        obtain ⟨y,_,cy⟩ := oldf.2.2 c cr
        change z = u p at v; subst z
        exact ⟨p,pr,Or.inr ⟨r,b,br,c,cr,bc,x,y,bx,cy,law b c p x y br cr bc bx cy⟩⟩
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

#print axioms gh_actual_binary_pair_stamp_next
end UltimateL.Intro.RankMarker
