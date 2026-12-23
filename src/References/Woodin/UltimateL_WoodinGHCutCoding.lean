import UltimateL_WoodinGHCutChart

/-! Local Moschovakis coding with a separate homogeneous presentation for every column. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)
variable {α β γ δ ε : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

variable {η : M.Domain} (ord : M.IsOrdinal η) (rank : M.IsSetFunctionFromTo J F R η)
    (eval : GhResponseTest Z w R θ P)
variable (cmp : GhBinaryTest Z w R θ (GhRankLt (M := M) η F))
variable (onto : ∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i F)

variable {ρ h₀ : M.Domain}
    (tags : GhTags (M := M) R a b t u)
    (response : GhResponses (M := M) w R P)
    (emits : ∀ p y, Rd_entry_d p y D ↔ M.mem p R ∧ M.mem y R ∧ GhEmit Z w R a p y)

variable (runs : ∀ p y, M.mem p R → M.mem y R → ∀ i, Rd_entry_d y i F →
    ∀ E, GhCutEdges Z w R η F P a b t u i E →
      (Rd_entry_d p y U ↔ GhFiniteRun Z w R N D E z p y))

variable (less : GhBinaryTest Z w R θ (GhCutLess (M := M) η F o))

variable (series : ∀ i, M.mem i κ → GhBinaryTest Z w R θ (GhCutLess (M := M) η F i))
    (incl : M.MemberSubset κ η)

include real ad dc th ord rank onto series incl in
set_option maxHeartbeats 2600000 in
theorem gh_plain_chart_from_cuts (nonempty : ∃ j, M.mem j κ)
    (size : M.CardinalLessOrEqual J X κ) : GhPlainChart Z w R θ X := by
  obtain ⟨j,jk⟩ := nonempty
  obtain ⟨H,inj⟩ := size
  have wide : M.IsSetInjectionFromTo J H X η := by
    refine ⟨⟨inj.1.1,inj.1.2.1,?_⟩,inj.2⟩
    intro d dx
    obtain ⟨i,ik,di⟩ := inj.1.2.2 d dx
    exact ⟨i,incl i ik,di⟩
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  have yes := gh_pc_true Z real ad dc th (series j jk coord.1 coord.2.1)
  obtain ⟨P,resp,ev⟩ := gh_pc_responses Z real ad dc th yes
  obtain ⟨G,lift⟩ := gh_rank_lift Z real coord spl rank onto
  obtain ⟨a,b,t,u,tag⟩ := gh_tags Z real
  obtain ⟨N,pair,_⟩ := gh_pairing_od Z real
  obtain ⟨z,empty,hw⟩ := real.1.1.1
  obtainₛ D,_rel,emit := ⟪p,y ∈ R | GhEmit(w,R,a,p,y)⟫ using J
  obtain ⟨U,run⟩ := gh_cut_runs Z lift.1 w N D z P a b t u
  obtain ⟨L,fn,chart⟩ := gh_program_chart Z w R X H G U a
  have cover := gh_cut_coverage Z real pair empty hw ord lift.1 lift.2.1 tag resp emit run ad
  refine ⟨L,fn,gh_program_onto_injection Z real lift cover tag.ar tag.br tag.ab wide chart,?_⟩
  intro d dx A col
  obtain ⟨i,ik,di⟩ := inj.1.2.2 d dx
  apply gh_chart_column Z real wide chart dx di col
  have compare : GhBinaryTest Z w R θ (GhCutLess (M := M) η G i) :=
    gh_lift_cut_less Z real coord spl (series i ik) lift
  exact gh_pc_cut_row Z real ad dc th pair hw coord spl yes ord lift.1 ev lift.2.1 emit run
    compare (incl i ik) a

set_option maxHeartbeats 2600000 in
set_predicate GhLocalNorm / ghLocalNorm_m (w R θ κ) in M using Z, J, Z.1 :=
  ⟪∃ η F, Formula.satisfies_isOrdinal_iff(η) ∧ κ ⊆ η ∧
    Formula.satisfies_isFunctionFromTo_iff(F,R,η) ∧ (∀ i ∈ η, ∃ x ∈ R, rd_entry0_sat_l(x,i,F)) ∧
    ∀ i ∈ κ, ∃ Y, GhPresented(w,R,θ,Y) ∧
      ∀ p ∈ R, ∀ x ∈ R, ∀ y ∈ R, GhSplit(w,p,x,y) → (p ∈ Y ↔ GhCutLess(η,F,i,x,y))⟫

include real ad dc th in
theorem gh_local_norm_chart (nonempty : ∃ j, M.mem j κ)
    (size : M.CardinalLessOrEqual J X κ) (localNorm : GhLocalNorm Z w R θ κ) :
    GhPlainChart Z w R θ X := by
  obtain ⟨η,F,ord',sub,fn,cover,each⟩ := localNorm
  refine gh_plain_chart_from_cuts Z real ad dc th ord' fn cover ?_ sub nonempty size
  intro i ik
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  obtain ⟨Y,pres,test⟩ := each i ik
  apply gh_pc_binary Z real ad dc th coord
  refine ⟨Y,pres,fun p pf => ?_⟩
  exact test p ((real.2 p).mpr (fn0_function_l K pf))
    _ ((real.2 _).mpr (fn0_function_l K (coord.1.2.2 p pf)))
    _ ((real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 p pf))) (spl p pf)

#print axioms gh_plain_chart_from_cuts
#print axioms gh_local_norm_chart
end UltimateL.Intro.RankMarker
