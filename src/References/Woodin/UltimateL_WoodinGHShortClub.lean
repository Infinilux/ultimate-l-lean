import UltimateL_WoodinGHShortTape

/-! Keep the same ordinal and the same real on a club, with no assumption
on the cofinality of the relative rank. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D m k c u y l : M.Domain}

include Z in
set_option maxHeartbeats 1900000 in
theorem gh_short_root (tr : M.TransitiveSet T) (rd : Rd_closed_d T)
    (hw : M.IsOmega w) (wt : M.mem w T) (hit : GhShortHit (M:=M) T q x) :
    GhNativeRootDecoder (M:=M) T x ghShortDecode := by
  obtain ⟨qt,xt,yes⟩ := hit
  let ne : Nonempty {y // M.mem y T} := ⟨⟨x,xt⟩⟩
  let L := rt_model_l T ne
  let X : L.Domain := ⟨x,xt⟩
  let Q : L.Domain := ⟨q,qt⟩
  have pos := (gh_short_decode_read Z tr ne rd Q X).mp yes
  refine ⟨xt,(gh_raw_od_model_truth L X ghShortDecode gh_short_closed).mpr
    ⟨Q,gh_short_eval_ord Z tr ne rd Q X pos,?_⟩⟩
  intro y
  constructor
  · intro h
    have eq := gh_short_eval_unique Z tr ne rd ⟨w,wt⟩ Q y X hw
      ((gh_short_decode_read Z tr ne rd Q y).mp h) pos
    subst y
    exact fun _ => Iff.rfl
  intro hy
  have eq := (rt_model_ext_l Z.1 tr ne).eq_of_same_members y X hy
  subst y
  exact yes

include real wk reg ar seed ju in
theorem gh_short_club (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)
    (h : GhCutFrame Z Y w q x α X E) (xu : M.mem X U) :
    M.mem q κ ∧ GhShortHit (M:=M) U q x ∧
      ∃ H, Oc_club_d κ H ∧ ∀ b, M.mem b H → ∀ T, Ja_d (M:=M) S b T →
        M.TransitiveSet T ∧ (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
        GhShortHit (M:=M) T q x ∧ GhNativeRootDecoder (M:=M) T x ghShortDecode := by
  have lim := reg.isLimitOrdinal
  obtain ⟨_,qk,tape⟩ := gh_short_frame Z real wk reg ar seed ju ty uy h xu
  obtain ⟨tu,ru,_⟩ := gh_cut_ready Z real wk reg ar seed ju
  have wu := ja_ordinal_subset_l P₀ seed.transitive ju.1 ju.2 w wk
  obtain ⟨a,ak,L,jl,keep⟩ := gh_short_carry_root Z lim ju real.1 tape
  obtain ⟨D,dc,read⟩ := gh_club_ready Z real wk reg ar seed
  obtain ⟨P,pc,tail⟩ := oc_tail_club_l K lim ak
  obtain ⟨H,hc,test⟩ := oc_inter_club_l J Z real.1 wk reg dc pc
  refine ⟨qk,(gh_short_tape_read Z tu ru real.1 wu).mpr tape,H,hc,fun b bh T jt => ?_⟩
  obtain ⟨bd,bp⟩ := (test b).mp bh
  obtain ⟨bk,ab⟩ := (tail b).mp bp
  have lt := ja_mono_l S P₀ (jt.1.transitive a ab) jl.2 jt.2
  have sub := ja_mono_l S P₀ (lim.1.transitive b bk) jt.2 ju.2
  obtain ⟨tt,rt,ready⟩ := (read b bd).2.2 T jt.2
  have wt := ja_ordinal_subset_l P₀ seed.transitive jt.1 jt.2 w (read b bd).1
  have low := (gh_short_tape_read Z tt rt real.1 wt).mpr (keep T lt sub)
  exact ⟨tt,ready,low,gh_short_root Z tt rt real.1 wt low⟩

#print axioms gh_short_root
#print axioms gh_short_club
end UltimateL.Intro.RankMarker
