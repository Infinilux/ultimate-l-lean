import UltimateL_WoodinGHSlidingSpillRank
import UltimateL_WoodinGHSlidingCardinal
import UltimateL_WoodinGHHullOmega
import UltimateL_WoodinGHHfRank

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}


include Z in
/-- A regular bookkeeping cut (the actual first uncountable initial
ordinal) lies at or below ζ, despite ζ itself having ambient cf ω. -/
theorem gh_sliding_spill_regular
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (ad : AD_d J)
    (xr : M.mem x R) (hard : GhSlidingHard Z w R I x f g E A S U β ζ) :
    ∃ κ C, M.mem w κ ∧ M.IsRegularCardinal J κ ∧ M.MemberSubset κ ζ ∧ Ja_d S κ C := by
  have zc := gh_sliding_hard_cardinal Z real ad idx xr hard
  have wz := gh_sliding_hard_uncountable Z real idx xr hard
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber Z J w
  have reg := gh_hull_omega_regular Z real.1 dc hart
  obtain ⟨C,jc⟩ := ja_value_exists_l S P₀ κ
  refine ⟨κ,C,gh_hull_omega_lt Z real.1 hart,reg,?_,hart.1,jc⟩
  rcases KP.ordinal_trichotomy_l K hart.1 zc.1 with eq|lt|gt
  · exact eq ▸ fun _ => id
  · exact zc.1.transitive κ lt
  exact (ZF.cardinal_not_le_member_l J Z zc wz ((hart.2 ζ zc.1).mp gt)).elim

include Z in
theorem gh_spill_successor_mem (lim : M.IsLimitOrdinal κ)
    (iκ : M.mem i κ) (ji : M.SuccessorOf j i) : M.mem j κ := by
  obtain ⟨d,dk,id⟩ := lim.2.2 i iκ
  have sd : M.MemberSubset j d := by
    intro y yj
    rcases (ji y).mp yj with yi|eq
    · exact (lim.1.mem dk).transitive i id y yi
    obtain rfl := Z.1.eq_of_same_members y i eq
    exact id
  rcases KP.ordinal_trichotomy_l K (KP.successor_isOrdinal K (lim.1.mem iκ) ji)
      (lim.1.mem dk) with eq|lt|gt
  · exact eq ▸ dk
  · exact lim.1.transitive d dk j lt
  exact (KP.mem_irrefl_d K d (sd d gt)).elim

include Z in
set_option maxHeartbeats 1900000 in
/-- Recover the *original* full α-history by taking its τ-prefix
to the true regular cut and adding the final ordered pair. Neither
the original history nor its bounding set is presupposed in L. -/
theorem gh_sliding_spill_history
    (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (jc : Ja_d S κ C) (cl : M.MemberSubset C L)
    (tu : M.TransitiveSet U) (ru : Rd_closed_d U) (lu : M.MemberSubset L U)
    (rl : Rd_closed_d L) (xl : M.mem X L)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ)
    (du : M.mem D U) (fu : M.mem F U) (cert : ∀ t, M.mem t U → Vc_d α X D F t) :
    M.mem F L := by
  have xu := lu X xl
  have cu : M.MemberSubset C U := fun y h => lu y (cl y h)
  obtain ⟨oa,fn,_⟩ := cert X xu
  have ta := st.predecessor_mem
  obtain ⟨P,pd,tp⟩ := fn.2.1 τ ta
  obtain ⟨px,rp⟩ := gh_rank_history_value Z tu ru xu du fu cert tp
  have pu := tu X xu P px
  have pc := gh_hf_rank Z real wk reg ar seed jc tu cu pu rp
    (fun i it => ((sw i).mp it).imp_right (Z.1.eq_of_same_members i w))
  have tk := gh_spill_successor_mem Z reg.isLimitOrdinal wk sw
  have tl := cl τ (ja_ordinal_subset_l P₀ seed.transitive jc.1 jc.2 τ tk)
  obtain ⟨G,res⟩ := ZF.exists_restriction Z J F τ
  have gu := gh_restriction_stays Z fu (lu τ tl) res ru
  have gn := fn0_of_function_l K (res.isSetFunctionFromTo (fn0_function_l K fn)
    (oa.transitive.memberSubset ta))
  have move {j W t} (jt : M.MemberSubset j τ) (h : Vc_step_d j D F W t) :
      Vc_step_d j D G W t := by
    refine h.trans ⟨?_,?_⟩
    · rintro ⟨l,lj,V,vd,lv,sub⟩
      exact ⟨l,lj,V,vd,(res.2 l V).mpr ⟨jt l lj,lv⟩,sub⟩
    rintro ⟨l,lj,V,vd,lv,sub⟩
    exact ⟨l,lj,V,vd,((res.2 l V).mp lv).2,sub⟩
  have gp t (tu' : M.mem t U) : Vc_d τ P D G t := by
    refine ⟨oa.mem ta,gn,?_,move (fun _ => id) ((cert t tu').2.2.1 τ ta P pd tp)⟩
    intro j jt W wd jw
    exact move ((oa.mem ta).transitive.memberSubset jt)
      ((cert t tu').2.2.1 j (oa.transitive τ ta j jt) W wd ((res.2 j W).mp jw).2)
  have gc := (gh_cut_rank_history Z real wk reg ar seed jc tu pu du gu gp pc).2.1
  obtain ⟨p,pair,pf⟩ := tp
  have pl := rl .opair τ P τ tl (cl P pc) tl p (rd_opair_value_l Z.1 pair)
  obtain ⟨H,hl,ins⟩ := rd_insert_closed_l K rl (cl G gc) pl
  have ff := fn0_function_l K fn
  have gf := fn0_function_l K gn
  have eq : H=F := by
    apply Z.1.eq_of_same_members
    intro y
    rw [ins]
    constructor
    · rintro (yg|rfl)
      · obtain ⟨i,V,iv⟩ := gf.1.1 y yg
        obtain ⟨z,zv,zf⟩ := ((res.2 i V).mp ⟨y,iv,yg⟩).2
        exact kpair_unique_l M Z.1 zv iv ▸ zf
      · exact pf
    · intro yf
      obtain ⟨i,V,iv⟩ := ff.1.1 y yf
      have iy : Rd_entry_d i V F := ⟨y,iv,yf⟩
      rcases (st i).mp (ff.input_mem_of_pairMember iy) with it|same
      · obtain ⟨z,zv,zg⟩ := (res.2 i V).mpr ⟨it,iy⟩
        exact .inl (kpair_unique_l M Z.1 zv iv ▸ zg)
      obtain rfl := Z.1.eq_of_same_members i τ same
      have ev := ff.1.2 i V P iy ⟨p,pair,pf⟩
      subst V
      exact .inr (kpair_unique_l M Z.1 iv pair)
  exact eq ▸ hl

#print axioms gh_sliding_spill_regular
#print axioms gh_sliding_spill_history
end UltimateL.Intro.RankMarker
