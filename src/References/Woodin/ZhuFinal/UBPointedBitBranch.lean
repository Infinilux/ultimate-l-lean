import UBPointedBitFusion
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

/-- All input graph bits are realized by an actual output branch.
Its full indexed path consists of true compatible node projections. -/
theorem vp_bit_branch {w R F T P U L H a x : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w)
    (space : Fseq_space_d J w w F) (np : Npair_d J w P)
    (tree : Tree_d F T) (split : Split_d J w F P U L H)
    (duplicate : ∀ b,M.mem b U → ∃ s,M.mem s T ∧ Fp_d J w P b s s)
    (au : M.mem a U) :
    ∃ y C,M.mem y R ∧ Branch_d F T y ∧
      M.IsSetFunctionFromTo J C w U ∧
      (∀ o,(∀ q,¬ M.mem q o)→Rd_entry_d o a C) ∧
      (∀ n m b c,M.SuccessorOf m n → Rd_entry_d n b C → Rd_entry_d m c C →
        VpBitStep Z P x L H n b c) ∧
      ∀ n b,Rd_entry_d n b C → Pre_d J w P b y := by
  obtain ⟨C,cf,start,step⟩ := vp_bit_path Z real.1 dc split au (x:=x)
  have child n m b c (sm : M.SuccessorOf m n) (nb : Rd_entry_d n b C) (mc : Rd_entry_d m c C) :
      Rd_entry_d b c L ∨ Rd_entry_d b c H :=
    (step n m b c sm nb mc).imp And.right And.right
  obtain ⟨t,tf,union,cover⟩ := vp_chain_fusion Z real.1 space np split cf child
  obtain ⟨y,z,yf,zf,yp⟩ := rp_decode_l J Z np tf
  have proj {n b : M.Domain} (nb : Rd_entry_d n b C) :
      ∃ s,M.mem s T ∧ Fp_d J w P b s s ∧ M.MemberSubset s y := by
    obtain ⟨s,st,fp⟩ := duplicate b (cf.output_mem_of_pairMember nb)
    have bsub : M.MemberSubset b t := fun u ub=>(union u).mpr ⟨n,b,nb,ub⟩
    obtain ⟨m,mw,sf,sf',rp⟩ := fp
    exact ⟨s,st,⟨m,mw,sf,sf',rp⟩,((rp_subset_l J np sf sf' rp yp).mp bsub).1⟩
  have branch : Branch_d F T y := by
    intro s sf sy
    obtain ⟨n,nw,snf⟩ := (space s).mp sf
    obtain ⟨b,bu,nb⟩ := cf.2.2 n nw
    obtain ⟨m,mw,bf⟩ := (space b).mp (split.1 b bu)
    obtain ⟨v,vt,fp,vy⟩ := proj nb
    have vf := (fp_at_l J Z np fp bf).1
    have nm := vp_chain_length Z real.1 space np split cf child n nw b m nb bf
    exact tree.2 v vt s sf (ds_prefix_mono_l J snf vf.1 ((ds_restrict_iff_l J snf yf.1).mpr sy)
      ((ds_restrict_iff_l J vf yf.1).mpr vy) nm)
  exact ⟨y,C,(real.2 y).mpr yf,branch,cf,start,step,fun n b nb=>by
    obtain ⟨s,_,fp,sy⟩ := proj nb
    exact (pre_iff_l J Z.1 np fp).mpr sy⟩

#print axioms vp_bit_branch
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
