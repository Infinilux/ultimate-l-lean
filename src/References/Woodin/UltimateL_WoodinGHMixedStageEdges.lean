import UltimateL_WoodinGHStarLifts
/-! Actual membership between names of different stages, not disjoint
unions of edge diagrams. The old name can be moved towards a later
chart on either side of the membership comparison. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g S F G H : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

set_predicate GhMixedEdge / ghMixedEdge_m (F G a b) in M :=
  ⟪∃ x y, rd_entry0_sat_l(a,x,F) ∧ rd_entry0_sat_l(b,y,G) ∧ x ∈ y⟫

include real ad dc th in
set_option maxHeartbeats 1000000 in
theorem gh_mixed_stage_edges_pc (stamp : GhFixedStarStamp Z w R θ f g S H)
    (fval : ∀ a, M.mem a R → ∃ x, Rd_entry_d a x F) (gval : ∀ a, M.mem a R → ∃ x, Rd_entry_d a x G)
    (first : GhStageLift Z w R θ f g F H) (second : GhStageLift Z w R θ f g G H) :
    GhBinaryTest Z w R θ (GhMixedEdge (M:=M) F G) := by
  obtain ⟨T,E,P,_,pres,wc,rd',actual,_⟩ := stamp
  obtain ⟨B,bp,btot,blaw⟩ := first
  obtain ⟨D,dp,dtot,dlaw⟩ := second
  have rd a b : Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c E :=
    (rd' a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)
  have ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P) := @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres rd
  have bpc : GhBinaryTest Z w R θ (GhLiftCell (M:=M) w f g B) := @gh_presented_lift_cell_pc _ Z w R θ f g real ad dc th B bp
  have dpc : GhBinaryTest Z w R θ (GhLiftCell (M:=M) w f g D) := @gh_presented_lift_cell_pc _ Z w R θ f g real ad dc th D dp
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  intro A Q na nq
  let t a b p q := GhLiftCell (M:=M) w f g B a p ∧ GhLiftCell (M:=M) w f g D b q ∧ Rd_entry_d p q P
  have projected : GhPointclass Z w R θ (fun k => ∃ p, M.mem p R ∧ ∃ q, M.mem q R ∧ t (A k) (Q k) p q) := by
    refine gh_pc_ex Z real ad dc th co (body := fun x p => ∃ q, M.mem q R ∧ t (A x) (Q x) p q) ?_
    refine gh_pc_ex Z real ad dc th co (body := fun x q => t (A (l x)) (Q (l x)) (r x) q) ?_
    have aa := gh_real_comp Z real co.2.1 co.1
    have ll := gh_real_comp Z real co.1 co.1
    exact gh_pc_and Z real ad dc th (bpc (gh_real_comp Z real na ll) aa)
      (gh_pc_and Z real ad dc th (dpc (gh_real_comp Z real nq ll) co.2.1) (ep aa co.2.1))
  apply gh_pc_congr Z projected
  intro k kf
  have ar := (real.2 (A k)).mpr (fn0_function_l K (na.2.2 k kf))
  have qr := (real.2 (Q k)).mpr (fn0_function_l K (nq.2.2 k kf))
  constructor
  · rintro ⟨p,pr,q,pr',cp,cq,ed⟩
    obtain ⟨x,ax⟩ := fval _ ar
    obtain ⟨y,by'⟩ := gval _ qr
    exact ⟨x,y,ax,by',(actual p q x y ((blaw _ ar p pr cp x).mp ax) ((dlaw _ qr q pr' cq y).mp by')).mp ed⟩
  · rintro ⟨x,y,ax,by',mem⟩
    obtain ⟨p,pr,cp⟩ := btot _ ar
    obtain ⟨q,pr',cq⟩ := dtot _ qr
    exact ⟨p,pr,q,pr',cp,cq,(actual p q x y ((blaw _ ar p pr cp x).mp ax) ((dlaw _ qr q pr' cq y).mp by')).mpr mem⟩

include real ad dc th in
theorem gh_all_mixed_stage_edges {V L : M.Domain} (seqF : M.IsSetFunctionFromTo J L w V)
    (stamp : ∀ i, M.mem i w → ∀ F, Rd_entry_d i F L → GhFixedStarStamp Z w R θ f g S F)
    (lift : ∀ j, M.mem j w → ∀ H, Rd_entry_d j H L → ∀ i, (i=j ∨ M.mem i j) →
      ∀ F, Rd_entry_d i F L → GhStageLift Z w R θ f g F H)
    {i j : M.Domain} (iw : M.mem i w) (jw : M.mem j w)
    (if' : Rd_entry_d i F L) (jg : Rd_entry_d j G L) : GhBinaryTest Z w R θ (GhMixedEdge (M:=M) F G) := by
  have val {i F} (iw : M.mem i w) (u : Rd_entry_d i F L) a (ar : M.mem a R) : ∃ x, Rd_entry_d a x F := by
    obtain ⟨_,_,_,_,_,wc,_⟩ := stamp i iw F u
    obtain ⟨x,_,ax⟩ := wc.function.2.1 a ar; exact ⟨x,ax⟩
  have ord := real.1.isOrdinal K
  rcases KP.ordinal_trichotomy_l K (ord.mem iw) (ord.mem jw) with rfl|lt|gt
  · obtain rfl := seqF.1.2 i F G if' jg
    exact @gh_mixed_stage_edges_pc _ Z w R θ f g S F F F real ad dc th (stamp i iw F if') (val iw if') (val iw if') (lift i iw F if' i (.inl rfl) F if') (lift i iw F if' i (.inl rfl) F if')
  · exact @gh_mixed_stage_edges_pc _ Z w R θ f g S F G G real ad dc th (stamp j jw G jg) (val iw if') (val jw jg) (lift j jw G jg i (.inr lt) F if') (lift j jw G jg j (.inl rfl) G jg)
  · exact @gh_mixed_stage_edges_pc _ Z w R θ f g S F G F real ad dc th (stamp i iw F if') (val iw if') (val jw jg) (lift i iw F if' i (.inl rfl) F if') (lift i iw F if' j (.inr gt) G jg)
#print axioms gh_all_mixed_stage_edges
end UltimateL.Intro.RankMarker
