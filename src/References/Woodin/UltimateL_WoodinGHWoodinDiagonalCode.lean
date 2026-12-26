import UltimateL_WoodinGHWoodinProductRead
import UltimateL_WoodinGHWoodinProductEnrich
import UltimateL_WoodinGHWoodinProductInHod
import UltimateL_WoodinGHWoodinProjectionImage

/-! Woodin (1.3), (2.1) and (3.1) for the original (possibly very
high rank) input syntax. Its constant ultraproduct need not equal
the original code as a set. Nevertheless its actual collapsed syntax
has the same truth on *every* ambient real, including reals absent
from the original product. One code works simultaneously for all pairs. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF) {I U F P w S : M.Domain}
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
local_alias "e" => fullMap Z hw dc params u cc
set_option maxHeartbeats 3500000

include Z in
private theorem old_hod {a b y : M.Domain} (ab : Ob_d b a) (v : Hb_d a y) : Hb_d b y := by
  obtain ⟨T,tr,yt,od⟩ := v
  exact ⟨T,tr,yt,fun z hz => oa_bracket_l.mpr (ob_trans_l Z ab (oa_bracket_l.mp (od z hz)))⟩

/-- Read the genuine constant *code* on nonconstant/ground-absent
reals by enriching the comparison product, never by postulating that
each real already belongs in every original fibre. -/
theorem diagonal_code {b c : M.Domain}
    (space : Fseq_space_d J w w S) (pairs : ∀ i p, Rd_entry_d i p F ↔ M.mem i I ∧ KPair_d M p b i)
    (ub : Ob_d b U) (hc : Hb_d b c) (valid : GhWideCode Z w S c) :
    ∃ s : Section I F, (∀ i : Index I, val s i=c) ∧ Hb_d b (e.map (germ u.1 s)) ∧
      GhWideCode Z w S (e.map (germ u.1 s)) ∧
      (∀ x, Fn0_d w w x → (GhWideCodeRead Z w S (e.map (germ u.1 s)) x ↔ GhWideCodeRead Z w S c x)) ∧
      ∀ R, Baire_d J w R → ∀ f g x, GhWideProjection Z w R S (e.map (germ u.1 s)) f g x ↔
        GhWideProjection Z w R S c f g x := by
  obtain ⟨s,sv⟩ := constant_section (F:=F) Z c (fun i p ip =>
    old_hod Z (ob_pair_components_l Z p (ob_parameter_l Z p) ((pairs i p).mp ip).2).1 hc)
  obtain ⟨W,wr,_⟩ := rigid_omega Z hw dc params u cc
  obtain ⟨A,ar⟩ := constant_section (F:=F) Z S (fun _ p _ => by
    obtain ⟨a,h⟩ := row_space Z hw space p
    exact h ▸ a.property)
  have rows : Large I U (fun i => GhWideCode Z w S (val s i)) :=
    ⟨I,u.1.2.1,fun i _ => by change GhWideCode Z w S (val s i); rw [sv i]; exact valid⟩
  have code := (native_wide_valid Z hw dc params u cc space W A s wr ar).mpr rows
  have read (x : M.Domain) (xf : Fn0_d w w x) :
      GhWideCodeRead Z w S (e.map (germ u.1 s)) x ↔ GhWideCodeRead Z w S c x := by
    obtain ⟨Q,QF,qpar,en,r,rv,rx,old⟩ := real_enrichment Z hw dc params u cc xf
    have test := native_wide_read Z hw dc qpar u cc space (promote Z en W) (promote Z en A)
      (promote Z en s) r wr ar rows
    rw [old s,rx] at test
    apply test.trans
    constructor
    · intro large
      obtain ⟨i,hit⟩ := large_inhabited u large
      change GhWideCodeRead Z w S (val s i) (val r i) at hit
      simpa only [sv i,rv i] using hit
    · intro hit
      refine ⟨I,u.1.2.1,fun i _ => ?_⟩
      change GhWideCodeRead Z w S (val s i) (val r i)
      simpa only [sv i,rv i] using hit
  refine ⟨s,sv,paired_full_range_hod Z hw dc params u cc ub (ob_parameter_l Z b) pairs _,code,read,?_⟩
  intro R re f g x
  constructor
  · rintro ⟨y,t,yr,tr,p,hit⟩
    exact ⟨y,t,yr,tr,p,(read t (fn0_of_function_l K ((re.2 t).mp tr))).mp hit⟩
  · rintro ⟨y,t,yr,tr,p,hit⟩
    exact ⟨y,t,yr,tr,p,(read t (fn0_of_function_l K ((re.2 t).mp tr))).mpr hit⟩

#print axioms diagonal_code
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
