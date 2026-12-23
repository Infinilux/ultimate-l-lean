import UltimateL_WoodinGHNativeStarOmega
/-! Homogeneously presented name translations between any two stages in
the model's own ω, with no externally chosen sequence of translations. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g h C V S F G H L : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)

set_predicate GhLiftCell / ghLiftCell_m (w f g B a p) in M :=
  ⟪∃ c ∈ B, GhCodePair(w,f,g,a,p,c)⟫

set_predicate GhStageLift / ghStageLift_m (w R θ f g F H) in M using Z, J, Z.1 :=
  ⟪∃ B, GhPresented(w,R,θ,B) ∧ (∀ a ∈ R, ∃ p ∈ R, GhLiftCell(w,f,g,B,a,p)) ∧
    (∀ a ∈ R, ∀ p ∈ R, GhLiftCell(w,f,g,B,a,p) →
       ∀ x, rd_entry0_sat_l(a,x,F) ↔ rd_entry0_sat_l(p,x,H))⟫

include real ad dc th in
theorem gh_presented_lift_cell_pc {B : M.Domain} (p : GhPresented Z w R θ B) :
    GhBinaryTest Z w R θ (GhLiftCell (M := M) w f g B) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have sub : M.MemberSubset B R := by
    obtain ⟨_,_,_,_,_,_,h⟩ := p
    exact fun a ab => ((h a).mp ab).1
  have pred : GhPointclass Z w R θ (fun a => M.mem a B) := ⟨B,p,fun _ _ => Iff.rfl⟩
  intro A Q na nq
  have c := gh_pc_ex Z real ad dc th co (body := fun x c => M.mem c B ∧ GhCodePair w f g (A x) (Q x) c)
    (gh_pc_and Z real ad dc th (gh_pc_subst Z real ad dc th co.2.1 pred)
     (gh_pc_name_pair Z real ad dc th top (gh_real_comp Z real na co.1) (gh_real_comp Z real nq co.1) co.2.1 f g))
  apply gh_pc_congr Z c
  exact fun _ _ => ⟨fun ⟨c,_,b,cc⟩ => ⟨c,b,cc⟩,fun ⟨c,b,cc⟩ => ⟨c,sub c b,b,cc⟩⟩

include real ad dc th idx in
theorem gh_stage_lift_from_test {test : M.Domain → M.Domain → Prop}
    (pc : GhBinaryTest Z w R θ test) (tot : ∀ a, M.mem a R → ∃ p, M.mem p R ∧ test a p)
    (correct : ∀ a p, M.mem a R → M.mem p R → test a p → ∀ x, Rd_entry_d a x F ↔ Rd_entry_d p x H) :
    GhStageLift Z w R θ f g F H := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  obtain ⟨B,bp,hit⟩ := gh_pc_paired_image Z real ad dc th co (gh_pc_unconditional_top Z real ad dc th) (Q:=test) @pc f g
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  refine ⟨B,bp,?_,?_⟩
  · intro a ar
    obtain ⟨p,pr,t⟩ := tot a ar
    obtain ⟨c,cc⟩ := gh_codePair_exists Z real.1 idx (rf a ar) (rf p pr)
    exact ⟨p,pr,c,(hit c cc.1).mpr ⟨a,ar,p,pr,cc,t⟩,cc⟩
  · rintro a ar p pr ⟨c,cb,cc⟩
    obtain ⟨b,br,q,qr,pq,t⟩ := (hit c cc.1).mp cb
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf p pr) (rf b br) (rf q qr) cc pq
    exact correct a p ar pr t

include real ad dc th idx in
theorem gh_stage_lift_id (F : M.Domain) : GhStageLift Z w R θ f g F F := by
  apply gh_stage_lift_from_test Z real ad dc th idx (test := fun a b => a=b)
  · intro A B a b
    exact gh_pc_eq Z real ad dc th (gh_pc_unconditional_top Z real ad dc th) a b
  · exact fun a ar => ⟨a,ar,rfl⟩
  · rintro a _ _ _ rfl x; rfl

include real ad dc th idx in
theorem gh_stage_lift_next (hr : M.mem h R) (hg : h ≠ g)
    (old : GhStageLift Z w R θ f g F G)
    (step : ∀ a z, Rd_entry_d a z H ↔ M.mem a R ∧ GhStarStep (M := M) w R f g h S G a z) :
    GhStageLift Z w R θ f g F H := by
  obtain ⟨B,bp,tot,law⟩ := old
  let test a q := ∃ p, M.mem p R ∧ GhLiftCell (M:=M) w f g B a p ∧ GhCodePair w f g p h q
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have ep : GhBinaryTest Z w R θ (GhLiftCell (M:=M) w f g B) := @gh_presented_lift_cell_pc _ Z w R θ f g real ad dc th B bp
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  apply gh_stage_lift_from_test Z real ad dc th idx (test := test)
  · intro A Q na nq
    apply gh_pc_ex Z real ad dc th co (body := fun x p => GhLiftCell (M:=M) w f g B (A x) p ∧ GhCodePair w f g p h (Q x))
    exact gh_pc_and Z real ad dc th (ep (gh_real_comp Z real na co.1) co.2.1)
      (gh_pc_name_tag Z real ad dc th co (gh_pc_unconditional_top Z real ad dc th) co.2.1 (gh_real_comp Z real nq co.1) f g h hr)
  · intro a ar
    obtain ⟨p,pr,c⟩ := tot a ar
    obtain ⟨q,cc⟩ := gh_codePair_exists Z real.1 idx (rf p pr) (rf h hr)
    exact ⟨q,(real.2 q).mpr (fn0_function_l K cc.1),p,pr,c,cc⟩
  · rintro a q ar qr ⟨p,pr,c,cc⟩ x
    refine (law a ar p pr c x).trans ⟨fun px => (step q x).mpr ⟨qr,p,pr,Or.inl ⟨Or.inl cc,px⟩⟩,?_⟩
    intro qx
    obtain ⟨b,br,⟨r,bx⟩|⟨r,_⟩⟩ := ((step _ _).mp qx).2
    · obtain ⟨_,eq⟩ := gh_route_unique Z real idx hr hg (i:=false) (j:=false) pr br (Or.inl cc) r
      exact eq ▸ bx
    · exact (hg (gh_codePair_inj Z idx (rf p pr) (rf h hr) (rf b br) idx.snd cc r).2).elim

include real ad dc th idx in
set_option maxHeartbeats 1250000 in
theorem gh_canonical_all_stage_lifts (hr : M.mem h R) (hg : h ≠ g)
    (seqF : M.IsSetFunctionFromTo J L w V)
    (step : ∀ i j G H, M.SuccessorOf j i → Rd_entry_d i G L → Rd_entry_d j H L →
      ∀ a z, Rd_entry_d a z H ↔ M.mem a R ∧ GhStarStep (M:=M) w R f g h S G a z) :
    ∀ j, M.mem j w → ∀ H, Rd_entry_d j H L → ∀ i, (i=j ∨ M.mem i j) →
      ∀ F, Rd_entry_d i F L → GhStageLift Z w R θ f g F H := by
  apply real.1.induction (fun j => ∀ H, Rd_entry_d j H L → ∀ i, (i=j ∨ M.mem i j) →
      ∀ F, Rd_entry_d i F L → GhStageLift Z w R θ f g F H)
  · obtainₛ B,bb := ⟪j ∈ w | ∀ H, rd_entry0_sat_l(j,H,L) → ∀ i, (GhEqual(i,j) ∨ i ∈ j) →
      ∀ F, rd_entry0_sat_l(i,F,L) → GhStageLift(w,R,θ,f,g,F,H)⟫ using J
    exact ⟨B,bb⟩
  · intro e emp H eh i le F ih
    rcases le with rfl|lt
    · exact (seqF.1.2 i F H ih eh) ▸ gh_stage_lift_id Z real ad dc th idx F
    · exact (emp _ lt).elim
  · intro k kw ih j sj H jh i ij F iff'
    rcases ij with rfl|lt
    · exact (seqF.1.2 i F H iff' jh) ▸ gh_stage_lift_id Z real ad dc th idx F
    · obtain ⟨G,_,kg⟩ := seqF.2.2 k kw
      have ik : i=k ∨ M.mem i k := ((sj i).mp lt).elim Or.inr (fun eq => Or.inl (Z.1.eq_of_same_members _ _ eq))
      exact gh_stage_lift_next Z real ad dc th idx hr hg (ih G kg i ik F iff') (step k j G H sj kg jh)
#print axioms gh_canonical_all_stage_lifts
end UltimateL.Intro.RankMarker
