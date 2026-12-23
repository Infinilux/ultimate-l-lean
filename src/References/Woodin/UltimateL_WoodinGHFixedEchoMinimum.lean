import UltimateL_WoodinGHFixedMinimumTransfer

/-! The same internal minimum survives the actual two-model change in the
fixed-code challenge. If the old small evaluator accepts that minimum,
the genuine nested pair has a strictly lower full-space rank exit. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w B C T q x α X A V E U D W P r u v b e m F k g R S : M.Domain}
variable {Y y s a : M.Domain}

def GhEchoMinimumProgress (w W R P U S D F m k g A s a : M.Domain) : Prop :=
  GhFixedTruthMinimum Z w W R P U S D F m k g A s a ∧
    (Ssat_d J W R P F m s a →
      ∃ s' a' z b, M.mem s' s ∧ GhFixedTruthMinimum Z w W R P U S D F m k g P s' a' ∧
        GhTruthExit Z w W R P U S D F m k g s' a' z b)

set_option maxHeartbeats 7400000 in
theorem gh_fixed_echo_minimum {N K₁ L U' D' : M.Domain} (hw : M.IsOmega w)
    (orig : GhHullMap Z w N B C e) (tn : M.TransitiveSet N) (rn : Rd_closed_d N)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (rc : Rd_closed_d C)
    (base : GhCutFrame Z B w q x α X A) (first : GhCutFrame Z C w q x α V E)
    (current : GhCutFrame Z N w q x α W P) (yn : M.mem Y N)
    (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (cy : M.mem C Y) (second : GhCutFrame Z Y w q y α U D)
    (arrow : GhEchoArrow Z true w y C Y q N K₁ q L) (rk : Rd_closed_d K₁)
    (next : GhCutFrame Z K₁ w q y α U' D')
    (atV : GhTruthAt Z w q x α V U E D m F k g R S r u v b)
    (mini : GhFixedTruthMinimum Z w V R E U S D F m k g A s a) :
    ∃ YN YK, (∃ c H, GhHoldTable Z N w W P m F c YN H) ∧
      (∃ c H, GhHoldTable Z K₁ w U' D' m F c YK H) ∧
      GhTruthRows Z A V R E W YN P F m ∧ GhTruthRows Z E U S D U' YK D' F m ∧
      GhEchoMinimumProgress Z w W YN P U' YK D' F m k g A s a := by
  obtain ⟨tape,⟨_,_,_,_,smR,sn,_,_⟩,_⟩ := atV
  obtain ⟨c₀,R',G,src⟩ := gh_hold_table Z hw orig.1 rc first tape
  obtain ⟨c₁,YN,H,xTab⟩ := gh_hold_table Z hw tn rn current tape
  obtain ⟨c₂,S',H',c₃,YK,H₃,yTab,kTab,_,_,_,sameY⟩ :=
    gh_truth_echo_rows Z hw orig.1 rc yh ty ry cy arrow rk first second next tape
  obtain ⟨_,_,_,_,smR',_⟩ := gh_hold_contents Z src
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 smR smR'
  obtain ⟨_,_,_,_,sn',_⟩ := gh_hold_contents Z yTab
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 sn sn'
  obtain ⟨_,_,_,pr,memN,evN⟩ := gh_hold_contents Z xTab
  obtain ⟨_,_,_,_,memK,evK⟩ := gh_hold_contents Z kTab
  have cn := fun z zc => tn Y yn z (ty C cy z zc)
  obtain ⟨xv,ae,stable,_⟩ := gh_hold_nested Z tb rb orig.1 orig.2.2.1 base first
  obtain ⟨vw,ep,_,_⟩ := gh_hold_nested Z orig.1 rc tn cn first current
  obtain ⟨wu,pd,stableN,_⟩ := gh_hold_nested Z tn rn arrow.1 (arrow.1 N arrow.2.2.1) current next
  have ap : M.MemberSubset A P := fun a aa => ep a (ae a aa)
  have rows := gh_hold_transfer Z hw orig rc tn rn tb rb (gh_hold_domain Z base).1 src xTab
    (gh_hold_levels Z hw orig rc tn rn base first current)
  have sameX : GhTruthRows Z A V R E W YN P F m := fun j jm a aa =>
    (rows j jm a (ae a aa) a (orig.2.2.2.1 a (tb A (gh_hold_domain Z base).2.2.2.2.1 a aa))).2
  have keep := gh_fixed_minimum_transfer Z stable xv (fun z zx => vw z (xv z zx)) ae ap
    sameX (fun j jm a aa => sameY j jm a (ae a aa)) mini
  refine ⟨YN,YK,⟨c₁,H,xTab⟩,⟨c₃,H₃,kTab⟩,sameX,sameY,keep,?_⟩
  intro yes
  exact (gh_prefix_full_or_exit Z ap stableN wu pd memN memK pr evN evK keep).resolve_left
    (fun ⟨_,_,_,neg,_⟩ => neg.2 yes)

set_option maxHeartbeats 6900000 in
theorem gh_cofinal_echo_minimum (φ : Formula 1 2) (hw : M.IsOmega w)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (rc : Rd_closed_d C)
    (base : GhCutFrame Z B w q x α X A) (first : GhCutFrame Z C w q x α V E)
    (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (cy : M.mem C Y) (second : GhCutFrame Z Y w q y α U D)
    (copies : GhHoldPivotCopies Z φ w B C T Y q x α V E U D r u v b e)
    (more : ∀ N, Kh_counted_d w N → ∃ K₁ s' L, Kh_counted_d w K₁ ∧ Kh_counted_d w L ∧
      GhEchoArrow Z true w y C Y q N K₁ s' L ∧ Rd_closed_d K₁ ∧
      GhFixedHit (M:=M) K₁ s' y ∧ GhMovePoint (M:=M) φ K₁ s' y)
    (atV : GhTruthAt Z w q x α V U E D m F k g R S r u v b)
    (mini : GhFixedTruthMinimum Z w V R E U S D F m k g A s a)
    {challenge : M.Domain} (small : Kh_counted_d w challenge) :
    ∃ N K₁ f back L W' P' U' D' YN YK,
      Kh_counted_d w N ∧ Kh_counted_d w K₁ ∧ M.mem challenge N ∧ M.mem Y N ∧ M.mem N K₁ ∧
      GhHullMap Z w N B C f ∧ GhHullMap Z w T Y N back ∧
      (∀ z z' z₀, Rd_entry_d z z' f → Rd_entry_d z' z₀ back → Rd_entry_d z z₀ e) ∧
      GhEchoArrow Z true w y C Y q N K₁ q L ∧ Rd_closed_d N ∧ Rd_closed_d K₁ ∧
      GhCutFrame Z N w q x α W' P' ∧ GhCutFrame Z K₁ w q y α U' D' ∧
      (∃ c H, GhHoldTable Z N w W' P' m F c YN H) ∧ (∃ c H, GhHoldTable Z K₁ w U' D' m F c YK H) ∧
      GhTruthRows Z A V R E W' YN P' F m ∧ GhTruthRows Z E U S D U' YK D' F m ∧
      GhEchoMinimumProgress Z w W' YN P' U' YK D' F m k g A s a := by
  obtain ⟨N,f,back,W',P',nh,an,yn,src,up,comm,rn,frame,_,_⟩ := copies challenge small
  obtain ⟨K₁,s',L,kh,_,arrow,rk,hit,_⟩ := more N nh
  have eq : s' = q := arrow.2.2.2.2.1
  subst s'
  have wk := arrow.1 N arrow.2.2.1 w (gh_hold_domain Z frame).1
  obtain ⟨β,U',D',next⟩ := (gh_cut_frames Z arrow.1 rk hw wk).mp hit
  obtain rfl := gh_move_height Z frame next
  obtain ⟨YN,YK,data⟩ := gh_fixed_echo_minimum Z hw src up.1 rn tb rb rc base first frame
    yn yh ty ry cy second arrow rk next atV mini
  exact ⟨N,K₁,f,back,L,W',P',U',D',YN,YK,nh,kh,an,yn,arrow.2.2.1,src,up,comm,arrow,rn,rk,frame,next,data⟩

#print axioms gh_fixed_echo_minimum
#print axioms gh_cofinal_echo_minimum
end UltimateL.Intro.RankMarker
