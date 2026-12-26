import UltimateL_WoodinGHNativeStarOmega
/-! Exact least star closure over the model's own ω. Minimality also
supplies the inclusion in an arbitrary suitable Jensen source. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g e h S F C V L T : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)

set_predicate GhOmegaHit / ghOmegaHit_m (w R L z) in M :=
  ⟪∃ i ∈ w, ∃ H, rd_entry0_sat_l(i,H,L) ∧ ∃ p ∈ R, rd_entry0_sat_l(p,z,H)⟫

def GhStarClosure (S T U : M.Domain) : Prop :=
  M.MemberSubset T U ∧
  (∀ x, M.mem x U → ∀ z, Pair_d M z S x → M.mem z U) ∧
  ∀ B, M.MemberSubset T B → (∀ x, M.mem x B → ∀ z, Pair_d M z S x → M.mem z B) → M.MemberSubset U B

include real idx in
set_option maxHeartbeats 1450000 in
theorem gh_star_omega_exact_range
    (ff : M.IsSetFunctionFromTo J F R T) (onto : M.IsSetSurjectiveOnto J F R T)
    (seqF : M.IsSetFunctionFromTo J L w V)
    (vr : ∀ H, M.mem H V ↔ M.IsSetFunctionFromTo J H R C)
    (zero : ∀ e, (∀ a, ¬ M.mem a e) → Rd_entry_d e F L)
    (step : ∀ i j H H', M.SuccessorOf j i → Rd_entry_d i H L → Rd_entry_d j H' L →
      ∀ a z, Rd_entry_d a z H' ↔ M.mem a R ∧ GhStarStep (M:=M) w R f g h S H a z)
    (stamp : ∀ i, M.mem i w → ∀ H, Rd_entry_d i H L → GhFixedStarStamp Z w R θ f g S H) :
    ∃ U, M.TransitiveSet U ∧ (∀ z, M.mem z U ↔ GhOmegaHit (M:=M) w R L z) ∧ GhStarClosure (M:=M) S T U := by
  obtainₛ U,ur := ⟪z ∈ C | GhOmegaHit(w,R,L,z)⟫
  have law z : M.mem z U ↔ GhOmegaHit (M:=M) w R L z := by
    apply (ur z).trans
    exact and_iff_right_of_imp (fun ⟨i,_,H,ih,p,_,pz⟩ => ((vr H).mp (seqF.output_mem_of_pairMember ih)).output_mem_of_pairMember pz)
  refine ⟨U,?_,law,?_,?_,?_⟩
  · intro z zu y yz
    obtain ⟨i,iw,H,ih,p,_,pz⟩ := (law z).mp zu
    obtain ⟨D,_,_,_,_,wf,_⟩ := stamp i iw H ih
    obtain ⟨q,qr,qy⟩ := wf.onto y (wf.transitive z (wf.function.bound_l pz).2 y yz)
    exact (law y).mpr ⟨i,iw,H,ih,q,qr,qy⟩
  · intro x xt
    obtain ⟨e,empty,ew⟩ := real.1.1.1
    obtain ⟨p,pr,px⟩ := onto x xt
    exact (law x).mpr ⟨e,ew,F,zero e empty,p,pr,px⟩
  · intro x xu z pair
    obtain ⟨i,iw,H,ih,p,pr,px⟩ := (law x).mp xu
    obtain ⟨j,sj,jw⟩ := real.1.1.2 i iw
    obtain ⟨H',_,jh⟩ := seqF.2.2 j jw
    obtain ⟨q,tag⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K ((real.2 p).mp pr)) idx.snd
    have qr := (real.2 _).mpr (fn0_function_l K tag.1)
    exact (law z).mpr ⟨j,jw,H',jh,q,qr,(step i j H H' sj ih jh q z).mpr ⟨qr,p,pr,Or.inr ⟨tag,x,px,pair⟩⟩⟩
  · intro B tb closed
    have below : ∀ i, M.mem i w → ∀ H, Rd_entry_d i H L → ∀ p, M.mem p R → ∀ z, Rd_entry_d p z H → M.mem z B := by
      apply real.1.induction (fun i => ∀ H, Rd_entry_d i H L → ∀ p, M.mem p R → ∀ z, Rd_entry_d p z H → M.mem z B)
      · obtainₛ D,dr := ⟪i ∈ w | ∀ H, rd_entry0_sat_l(i,H,L) → ∀ p ∈ R, ∀ z, rd_entry0_sat_l(p,z,H) → z ∈ B⟫ using J
        exact ⟨D,dr⟩
      · intro e emp H eh p _ z pz
        obtain rfl := seqF.1.2 e F H (zero e emp) eh
        exact tb z (ff.output_mem_of_pairMember pz)
      · intro i iw ih j sj H' jh a _ z az
        obtain ⟨H,_,ii⟩ := seqF.2.2 i iw
        obtain ⟨p,pr,⟨_,pz⟩|⟨_,x,px,pair⟩⟩ := ((step i j H H' sj ii jh a z).mp az).2
        · exact ih H ii p pr z pz
        · exact closed x (ih H ii p pr x px) z pair
    intro z zu
    obtain ⟨i,iw,H,ih,p,pr,pz⟩ := (law z).mp zu
    exact below i iw H ih p pr z pz
#print axioms gh_star_omega_exact_range
end UltimateL.Intro.RankMarker
