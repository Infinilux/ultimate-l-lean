import UltimateL_WoodinGHNormEarlierRaw

/-! Earlier-stage witnesses use the literal original winning section and its
stage interpreter. In particular the positive cell which forces the tag to
belong to an earlier stage is not a nonemptiness assumption. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead

include Z in
theorem gh_norm_fixed_goal_inhabited {w R x f g E : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (xr : M.mem x R) (er : M.MemberSubset E R) (goal : GhFixedGoal (M:=M) x f g E R) :
    ∃ c, M.mem c E := by
  obtain ⟨P,T,F,A,S,wc,read,edge,_,_,_,_,xt,_⟩ :=
    (gh_trace_native_decoder_iff Z real dc idx xr er decode decode_closed).mp goal
  obtain ⟨n,_,nw⟩ := real.1.1.1
  obtain ⟨k,_,nk⟩ := (fn0_of_function_l K ((real.2 x).mp xr)).2.1 n nw
  obtain ⟨u,_,ux⟩ := nk
  obtain ⟨b,_,bx⟩ := wc.onto x xt
  obtain ⟨a,_,au⟩ := wc.onto u (wc.transitive x xt u ux)
  obtain ⟨_,_,c,_,yc⟩ := (read a b).mp ((edge a b u x au bx).mpr ux)
  exact ⟨c,yc⟩

include Z in
theorem gh_norm_fixed_row_tag_mem {w R x f g E U t r : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Kc_index_d J w f g)
    (xr : M.mem x R) (er : M.MemberSubset E R) (goal : GhFixedGoal (M:=M) x f g E R)
    (read : ∀ z, M.mem z E → St_d U ghNormODRealRead_m (fun i => [z,r,t].get i)) : M.mem t U := by
  obtain ⟨z,ze⟩ := gh_norm_fixed_goal_inhabited Z real dc idx xr er goal
  obtain ⟨_,η,values,_⟩ := read z ze
  have e : (η.bound 2).val = t := values 2
  exact e ▸ (η.bound 2).property

include Z in
set_option maxHeartbeats 1100000 in
theorem gh_norm_raw_passing_stage_row {w R I x f g H T L G D t : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hr : M.MemberSubset H R) (base : GhNormChartBase (M:=M) w R f g T L G)
    (tag : GhNormChartTags (M:=M) w R f g H L G D t)
    (pass : GhNormAdmittedPass Z ev w R I x f g H) :
    ∃ r E, M.mem r R ∧ M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R ∧
      (∀ Y, M.MemberSubset Y R → GhFixedGoal (M:=M) x f g Y R → GhSignedReducible Z R I E Y) ∧
      ∀ z, M.mem z R → (M.mem z E ↔ St_d D ghNormODRealRead_m (fun i => [z,r,t].get i)) := by
  obtain ⟨r,E,rr,er,read,goal,least⟩ := (gh_norm_admitted_pass_iff Z ev w R I x f g H).mp pass
  refine ⟨r,E,rr,er,goal,least,?_⟩
  intro z zr
  rw [read z zr]
  constructor
  · rintro ⟨c,_,pc,yes⟩
    exact (gh_norm_actual_packet_reads Z real idx hr xr base tag rr zr pc).mp yes
  · intro ok
    obtain ⟨c,pc⟩ := gh_codePair_exists Z real.1 idx
      (fn0_of_function_l K ((real.2 r).mp rr)) (fn0_of_function_l K ((real.2 z).mp zr))
    exact ⟨c,(real.2 c).mpr (fn0_function_l K pc.1),pc,
      (gh_norm_actual_packet_reads Z real idx hr xr base tag rr zr pc).mpr ok⟩

/- Keep the literal old name of the ordinal tag. Only the actual stage
name changes; the base and *all* choices of real anchors are fixed. -/
include Z in
theorem gh_norm_earlier_tag_names {w R f g H T L G D U t : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (base : GhNormChartBase (M:=M) w R f g T L G)
    (tags : GhNormChartTags (M:=M) w R f g H L G D t) (ut : M.mem U T) :
    ∃ m m', M.mem m R ∧ M.mem m' R ∧
      (∀ u, M.mem u R → (u=m ↔ ∃ c, M.mem c H ∧ GhCodePair w f g u g c)) ∧
      ∀ H', (∀ u, M.mem u R → (M.mem u L ↔ ∃ c, M.mem c H' ∧ GhCodePair w f g u f c)) →
        (∀ u, M.mem u R → (u=m' ↔ ∃ c, M.mem c H' ∧ GhCodePair w f g u g c)) →
        GhNormChartTags (M:=M) w R f g H' L G U t := by
  obtain ⟨a,ar,_,_,m,mr,_,an,_,_,mt⟩ := tags
  obtain ⟨_,_,_,wc,_⟩ := base
  obtain ⟨b,br,bn⟩ := wc.onto U ut
  obtain ⟨m',p'⟩ := gh_codePair_exists Z real.1 idx
    (fn0_of_function_l K ((real.2 a).mp ar)) (fn0_of_function_l K ((real.2 b).mp br))
  have mr' := (real.2 m').mpr (fn0_function_l K p'.1)
  have exteq (u v : M.Domain) : u=v ↔ ∀ i, M.mem i u ↔ M.mem i v :=
    ⟨fun h => h ▸ fun _ => Iff.rfl, Z.1.eq_of_same_members u v⟩
  exact ⟨m,m',mr,mr',fun u ur => (exteq u m).trans (mt u ur),fun H' left right =>
    ⟨a,ar,b,br,m',mr',p',an,bn,left,fun u ur => (exteq u m').symm.trans (right u ur)⟩⟩

#print axioms gh_norm_fixed_goal_inhabited
#print axioms gh_norm_fixed_row_tag_mem
#print axioms gh_norm_raw_passing_stage_row
#print axioms gh_norm_earlier_tag_names
end UltimateL.Intro.RankMarker
