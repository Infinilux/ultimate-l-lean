import UltimateL_WoodinGHPathSequence

/-! The union of the dependent choice sequence is an internal
total function. Each finite segment lies inside a single stage. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w A F n m p t f g x y h i j T : M.Domain} (hw : M.IsOmega w)

variable (type : ∀ f x, Rd_entry_d (M:=M) f x F → Fn0_d w A f)
    (pool : ∀ p, M.mem p T ↔ (∃ n, M.mem n w ∧ Fn0_d n A p) ∧ GhLivePath (M:=M) F p)
variable (ha : Hod_d A) (od : Od_d F) (sep : GhPathSeparates (M:=M) w F)

variable (uniq : ∀ x y i, Rd_entry_d (M:=M) x i h → Rd_entry_d y i h → x = y)
variable {Q : M.Domain} (dc : Dc_d J w)

variable (steps : GhPathSteps (M:=M) w A F h Q)
    (fn : M.IsSetFunctionFromTo J Q w T) (inc : Cc_increasing_d J Q)

include hw pool steps fn in
theorem gh_path_stage (iw : M.mem i w) :
    ∃ j p n, Rd_entry_d j p Q ∧ M.mem i n ∧ Fn0_d n A p := by
  obtain ⟨j,sj,jw⟩ := hw.1.2 i iw
  obtain ⟨p,pt,jp⟩ := fn.2.2 j jw
  obtain ⟨n,nw,pf⟩ := ((pool p).mp pt).1
  exact ⟨j,p,n,jp,gh_path_progress Z hw steps fn j jw p jp n nw pf i sj.predecessor_mem,pf⟩

include hw fn inc in
theorem gh_path_common (ip : Rd_entry_d i p Q) (jt : Rd_entry_d j t Q) :
    M.MemberSubset p t ∨ M.MemberSubset t p := by
  have ow := hw.isOrdinal K
  rcases KP.ordinal_trichotomy_l K (ow.mem (fn.input_mem_of_pairMember ip))
      (ow.mem (fn.input_mem_of_pairMember jt)) with eq|lt|gt
  · subst j
    obtain rfl := fn.1.2 i p t ip jt
    exact .inl (fun _ => id)
  · exact .inl (inc i j p t lt ip jt)
  exact .inr (inc j i t p gt jt ip)

include hw pool steps fn inc in
set_option maxHeartbeats 1800000 in
theorem gh_path_union :
    ∃ f, Fn0_d w A f ∧ Cc_union_d J Q f := by
  obtainₛ P,prod := ⟪w × A⟫ using J
  obtainₛ f,cut := ⟪d ∈ P | ∃ i p, rd_entry0_sat_l(i,p,Q) ∧ d ∈ p⟫
  have entry {a b} (ab : Rd_entry_d a b f) :
      ∃ i p, Rd_entry_d i p Q ∧ Rd_entry_d a b p := by
    obtain ⟨d,pair,df⟩ := ab
    obtain ⟨_,i,p,ip,dp⟩ := (cut d).mp df
    exact ⟨i,p,ip,d,pair,dp⟩
  have stage {i p} (ip : Rd_entry_d i p Q) :=
    ((pool p).mp (fn.output_mem_of_pairMember ip)).1
  have un : Cc_union_d J Q f := by
    intro d
    refine ⟨fun df => ((cut d).mp df).2,?_⟩
    rintro ⟨i,p,ip,dp⟩
    obtain ⟨n,nw,pf⟩ := stage ip
    obtain ⟨a,an,b,ba,pair⟩ := pf.1 d dp
    exact (cut d).mpr ⟨(prod d).mpr ⟨a,hw.transitive K n nw a an,b,ba,pair⟩,i,p,ip,dp⟩
  refine ⟨f,⟨fun d h => (prod d).mp ((cut d).mp h).1,?_,?_⟩,un⟩
  · intro i iw
    obtain ⟨j,p,n,jp,ii,pf⟩ := gh_path_stage Z hw pool steps fn iw
    obtain ⟨b,ba,d,pair,dp⟩ := pf.2.1 i ii
    exact ⟨b,ba,d,pair,(un d).mpr ⟨j,p,jp,dp⟩⟩
  intro a _ b _ c _ ab ac
  obtain ⟨i,p,ip,bp⟩ := entry ab
  obtain ⟨j,t,jt,ct⟩ := entry ac
  rcases gh_path_common Z hw fn inc ip jt with pt|tp
  · obtain ⟨_,_,tf⟩ := stage jt
    obtain ⟨d,pair,dp⟩ := bp
    exact (fn0_function_l K tf).1.2 a b c ⟨d,pair,pt _ dp⟩ ct
  obtain ⟨_,_,pf⟩ := stage ip
  obtain ⟨d,pair,dt⟩ := ct
  exact (fn0_function_l K pf).1.2 a b c bp ⟨d,pair,tp _ dt⟩

#print axioms gh_path_stage
#print axioms gh_path_common
#print axioms gh_path_union
end UltimateL.Intro.RankMarker
