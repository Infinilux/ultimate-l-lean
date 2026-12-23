import UltimateL_WoodinGHParameterTree
import UltimateL_WoodinGHFiniteModulus

/-! Project any relatively open subset of Baire space. One right digit chooses a witnessing length. Nodes are downward closed because a complete left prefix persists under extension. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

include Z hw in
theorem gh_parameter_length (zw : M.mem z w) (iw : M.mem i w) :
    ∃ n, M.mem n w ∧ M.mem z n ∧ M.mem i n := by
  obtain ⟨a,sa,aw⟩ := hw.1.2 z zw
  obtain ⟨b,sb,bw⟩ := hw.1.2 i iw
  obtain ⟨n,nw,an,bn⟩ := gh_max_nat Z (hw.isOrdinal K) aw bw
  exact ⟨n,nw,an z sa.predecessor_mem,bn i sb.predecessor_mem⟩

include real in
set_option maxHeartbeats 4000000 in
theorem gh_parameter_open_tree
    (loc : ∀ x, M.mem x B → ∃ n, M.mem n w ∧
      ∀ y, M.mem y R → Initial (M:=M) n x y → M.mem y B) :
    GhOrdinaryProjection Z w w B := by
  have hw := real.1
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtainₛ Q,prod := ⟪w × w⟫ using J
  obtain ⟨H,words⟩ := ZF.fseq_space_exists_l J Z hw Q
  obtainₛ T,read := ⟪s ∈ H | ∀ p a n, rd_entry0_sat_l(z,p,s) → kpair0_sat_l(p,a,n) →
    ∀ y ∈ R, (∀ i ∈ n, ∃ c u v, rd_entry0_sat_l(i,c,s) ∧ kpair0_sat_l(c,u,v) ∧ rd_entry0_sat_l(i,u,y)) →
      y ∈ B⟫ using J
  refine ⟨Q,H,T,prod,words,⟨fun s st => ((read s).mp st).1,?_⟩,?_⟩
  · intro s st t th ts
    refine (read t).mpr ⟨th,?_⟩
    rintro p a n ⟨l,zp,lt⟩ an y yr match'
    apply ((read s).mp st).2 p a n ⟨l,zp,ts l lt⟩ an y yr
    intro i hin
    obtain ⟨c,u,v,⟨b,ic,bt⟩,uv,iu⟩ := match' i hin
    exact ⟨c,u,v,⟨b,ic,ts b bt⟩,uv,iu⟩
  intro x xf
  constructor
  · rintro ⟨q,qf,branch,left⟩
    obtain ⟨p,pq,zp⟩ := qf.2.2 z zw
    obtain ⟨a,_,n,nw,an⟩ := (prod p).mp pq
    obtain ⟨m,mw,zm,nm⟩ := gh_parameter_length Z hw zw nw
    obtain ⟨s,sf,cut,_⟩ := ds_prefix_l J Z hw qf mw
    have sq := (ds_restrict_iff_l J sf qf.1).mp cut
    have keep i (im : M.mem i m) v (iv : Rd_entry_d i v q) : Rd_entry_d i v s := by
      obtain ⟨u,_,c,iu,cs⟩ := sf.2.2 i im
      obtain rfl := qf.1.2 i v u iv ⟨c,iu,sq c cs⟩
      exact ⟨c,iu,cs⟩
    have st := branch s ((words s).mpr ⟨m,mw,sf⟩) sq
    apply ((read s).mp st).2 p a n (keep z zm p zp) an x ((real.2 x).mpr left.1)
    intro i hin
    have im := ((hw.isOrdinal K).mem mw).transitive n nm i hin
    obtain ⟨u,_,iu⟩ := xf.2.1 i (hw.transitive K m mw i im)
    obtain ⟨c,v,ic,uv⟩ := (left.2 i u).mp iu
    exact ⟨c,u,v,keep i im c ic,uv,iu⟩
  intro xb
  obtain ⟨n,nw,near⟩ := loc x xb
  obtain ⟨h,hf,hc⟩ := ZF.exists_constantFunction Z J (source:=w) nw
  obtain ⟨q,fn,zip⟩ := td_zip_exists_l Z prod xf (fn0_of_function_l K hf)
  have left := gh_path_left Z xf (fn0_of_function_l K hf) zip
  refine ⟨q,fn0_function_l K fn,?_,left⟩
  intro s sh sq
  refine (read s).mpr ⟨sh,?_⟩
  rintro p a k ⟨l,zp,ls⟩ ak y yr match'
  obtain ⟨_,v,_,zv,pair⟩ := (zip z p).mp ⟨l,zp,sq l ls⟩
  obtain rfl := (J.injective ak pair).2
  obtain rfl := ((hc z k).mp zv).2
  apply near y yr
  intro i hin a' ia
  obtain ⟨c,u,v,⟨b,ic,bs⟩,uv,iu⟩ := match' i hin
  obtain rfl := left.1.1.2 i a' u ia ((left.2 i u).mpr ⟨c,v,⟨b,ic,sq b bs⟩,uv⟩)
  exact iu

#print axioms gh_parameter_length
#print axioms gh_parameter_open_tree
end UltimateL.Intro.RankMarker
