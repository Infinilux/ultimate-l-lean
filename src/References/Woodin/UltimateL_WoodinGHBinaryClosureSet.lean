import UltimateL_WoodinGHBinaryStageLifts
import UltimateL_WoodinGHStarClosureSet
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g e h S F C V L T : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)

def GhBinaryPairClosure (T U : M.Domain) : Prop :=
  M.MemberSubset T U ∧
  (∀ x y, M.mem x U → M.mem y U → ∀ z, Pair_d M z x y → M.mem z U) ∧
  ∀ B, M.MemberSubset T B → (∀ x y, M.mem x B → M.mem y B → ∀ z, Pair_d M z x y → M.mem z B) → M.MemberSubset U B

include real idx in
set_option maxHeartbeats 1450000 in
theorem gh_binary_pair_omega_exact_range
    (ff : M.IsSetFunctionFromTo J F R T) (onto : M.IsSetSurjectiveOnto J F R T)
    (seqF : M.IsSetFunctionFromTo J L w V)
    (vr : ∀ H, M.mem H V ↔ M.IsSetFunctionFromTo J H R C)
    (zero : ∀ e, (∀ a, ¬ M.mem a e) → Rd_entry_d e F L)
    (step : ∀ i j H H', M.SuccessorOf j i → Rd_entry_d i H L → Rd_entry_d j H' L →
      ∀ a z, Rd_entry_d a z H' ↔ M.mem a R ∧ GhBinaryPairStep (M:=M) w R f g h H a z)
    (lift : ∀ j, M.mem j w → ∀ H, Rd_entry_d j H L → ∀ i, (i=j ∨ M.mem i j) →
      ∀ F, Rd_entry_d i F L → GhStageLift Z w R θ f g F H)
    (stamp : ∀ i, M.mem i w → ∀ H, Rd_entry_d i H L → GhFixedStarStamp Z w R θ f g S H) :
    ∃ U, M.TransitiveSet U ∧ (∀ z, M.mem z U ↔ GhOmegaHit (M:=M) w R L z) ∧ GhBinaryPairClosure (M:=M) T U := by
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
  · intro x y xu yu z pair
    obtain ⟨i,iw,H,ih,p,pr,px⟩ := (law x).mp xu
    obtain ⟨j,jw,G,jg,q,qr,qy⟩ := (law y).mp yu
    have common : ∃ k, M.mem k w ∧ ∃ D, Rd_entry_d k D L ∧ ∃ b, M.mem b R ∧
        Rd_entry_d b x D ∧ ∃ c, M.mem c R ∧ Rd_entry_d c y D := by
      have ord := real.1.isOrdinal K
      rcases KP.ordinal_trichotomy_l K (ord.mem iw) (ord.mem jw) with rfl|lt|gt
      · obtain rfl := seqF.1.2 i H G ih jg
        exact ⟨i,iw,H,ih,p,pr,px,q,qr,qy⟩
      · obtain ⟨_,_,tot,rd⟩ := lift j jw G jg i (.inr lt) H ih
        obtain ⟨b,br,pb⟩ := tot p pr
        exact ⟨j,jw,G,jg,b,br,(rd p pr b br pb x).mp px,q,qr,qy⟩
      · obtain ⟨_,_,tot,rd⟩ := lift i iw H ih j (.inr gt) G jg
        obtain ⟨c,cr,qc⟩ := tot q qr
        exact ⟨i,iw,H,ih,p,pr,px,c,cr,(rd q qr c cr qc y).mp qy⟩
    obtain ⟨k,kw,D,kd,b,br,bx,c,cr,cy⟩ := common
    obtain ⟨k',next,kw'⟩ := real.1.1.2 k kw
    obtain ⟨D',_,kd'⟩ := seqF.2.2 k' kw'
    have rf t (tr : M.mem t R) := fn0_of_function_l K ((real.2 t).mp tr)
    obtain ⟨u,bc⟩ := gh_codePair_exists Z real.1 idx (rf b br) (rf c cr)
    have ur := (real.2 u).mpr (fn0_function_l K bc.1)
    obtain ⟨v,tag⟩ := gh_codePair_exists Z real.1 idx bc.1 idx.snd
    have vr' := (real.2 v).mpr (fn0_function_l K tag.1)
    exact (law z).mpr ⟨k',kw',D',kd',v,vr',(step k k' D D' next kd kd' v z).mpr
      ⟨vr',u,ur,Or.inr ⟨tag,b,br,c,cr,bc,x,y,bx,cy,pair⟩⟩⟩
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
        obtain ⟨p,pr,⟨_,pz⟩|⟨_,b,br,c,cr,_,x,y,bx,cy,pair⟩⟩ := ((step i j H H' sj ii jh a z).mp az).2
        · exact ih H ii p pr z pz
        · exact closed x y (ih H ii b br x bx) (ih H ii c cr y cy) z pair
    intro z zu
    obtain ⟨i,iw,H,ih,p,pr,pz⟩ := (law z).mp zu
    exact below i iw H ih p pr z pz
#print axioms gh_binary_pair_omega_exact_range
end UltimateL.Intro.RankMarker
