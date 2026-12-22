import UltimateL_WoodinGHMarkedStrict
import UltimateL_WoodinGHTraceMinimum

/-! A single graph sentence in HOD suffices. This direction never
requires elementary agreement for other formulas or named sections. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
open UltimateL.Sealing.Reduction

def GhTraceGraph (ω R f g x E : M.Domain) (φ : Formula 1 2) : Prop :=
  ∃ P, GhGraphTest Z ω R f g x E P φ ∧ GhMarked Z ω R f g P

theorem gh_native_marked_parameter {ω R f g E P x : M.Domain}
    (real : Baire_d J ω R) (idx : Kc_index_d J ω f g) (choice : Rcc_d J ω R)
    (code : GhSelectedCode (M := M) ω R f g x E P) (mark : GhMarked Z ω R f g P) :
    ∃ U G B T, Wc_map_d R P U G ∧ M.MemberSubset B R ∧ Seed (M := M) B R T ∧
      (∃ tu : M.mem T U, GhReadyAt (M := M) T U tu) ∧ DefinedOn (M := M) U x ∧
        Reduces (M := M) ω R B E := by
  obtain ⟨_,read,U,G,B,T,wf,edge,sub,seed,law,tu,ready⟩ := code
  obtain ⟨a,pa,tc⟩ := seed
  have au := wf.transitive T tu a tc.2.1
  have bu := wf.transitive a au B ((pa B).mpr (.inl rfl))
  have all := wf.transitive R (wf.transitive a au R ((pa R).mpr (.inr rfl)))
  refine ⟨U,G,B,T,wf,sub,⟨a,pa,tc⟩,⟨tu,ready⟩,law,?_⟩
  obtain ⟨b,br,bb⟩ := wf.onto B bu
  obtain ⟨S,sec,red⟩ := gh_pair_section_reduces Z real idx br read
  apply reduces_trans Z real _ red
  have fr := (real.2 f).mpr (fn0_function_l (ZF.modelsKP Z) idx.fst)
  obtain ⟨h,m,hit⟩ := gh_pair_map Z real idx fr
  refine ⟨h,m,fun y yr u _ yu => ?_⟩
  rw [sec]
  exact (gh_marked_reads_real Z real choice all wf edge mark yr (hit y u yu) bb).symm

variable (d : RankCut W)
local_alias "K" => d.model W
variable (k : K.Models ZFC)
local_alias "D" => ZFC.models_zf_l k

set_option maxHeartbeats 900000 in
theorem gh_descent_of_trace_graph_in (minimum : GhMinimumIn k)
    {w r x : K.Domain} (real : Baire_d (pairs k) w r)
    {E f g : H.Domain} (idx : Kc_index_d I w.val f g)
    {φ : Formula 1 2} (cl : φ.FreeClosed)
    (graph : GhTraceGraph W w.val r.val f g x.val E φ)
    (ub : LocalUBAt W d w.val r.val E) :
    CodedWitness W d D w r x := by
  have up := cut_baire_up W d D real
  let e : FullMap H H := ⟨id,fun _ _ h => h,fun a y =>
    ⟨fun h => ⟨y,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨P,test,mark⟩ := graph
  have code := gh_code_of_graph_test W (hod_zfc Z) e up up idx cl test
  have choice := gh_choice_of_full_reals W (hod_zfc Z) e up up
  obtain ⟨U,G,B,T,low,sb,st,⟨tu,rd⟩,od,red⟩ := gh_native_marked_parameter W up idx choice code mark
  have cert := localUBAt_of_reduces W d up red ub
  refine gh_coded_witness W d D (B := B) (T := T) (f := G) real sb cert st
    (fn0_function_l (ZF.modelsKP W) low.function) low.onto low.transitive tu rd od ?_
  intro b r' t eb er _ u
  obtain rfl : r' = r := Subtype.ext er
  subst B
  exact minimum real (fun z hz => sb z.val hz) (cut_ub_local W d D cert) u

theorem gh_descent_of_trace_graph (minimum : GhUBMinimum)
    (count : ∃ f : Nat → H.Domain, Function.Surjective f) (ult : Ultimate D)
    {w r x : K.Domain} (real : Baire_d (pairs k) w r)
    {E f g : H.Domain} (idx : Kc_index_d I w.val f g)
    {φ : Formula 1 2} (cl : φ.FreeClosed)
    (graph : GhTraceGraph W w.val r.val f g x.val E φ)
    (ub : LocalUBAt W d w.val r.val E) :
    CodedWitness W d D w r x := by
  have small := gh_count_submodel (V := H) (N := K) count Subtype.val (fun _ _ h => Subtype.ext h)
  exact gh_descent_of_trace_graph_in Z d k (minimum K k small ult.woodins) real idx cl graph ub

#print axioms gh_descent_of_trace_graph_in
#print axioms gh_native_marked_parameter
#print axioms gh_descent_of_trace_graph
end UltimateL.Intro.RankMarker
