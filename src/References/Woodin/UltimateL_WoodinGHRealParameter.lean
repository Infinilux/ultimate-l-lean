import UltimateL_WoodinGHTaggedSeed
import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalWitness

/-! Compress finite parameters to one real. The sequence consists of
members of the tagged subset, but its code is taken in the full
Baire space. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Wadge InnerModel.Relative

set_predicate GhSeqRead / ghSeqRead_m (ω R r s) in M using J :=
  ⟪Oa_seq_d(R,s) ∧ rs_code_sat_l(ω,s,r)⟫

set_predicate GhValue / ghValue_m (q A r x) in M using J :=
  ⟪∃ p, kpair0_sat_l(p,A,r) ∧ Ob_eval_d(q,p,x)⟫

variable {ω R s B A S q r x y : M.Domain}

include Z in
theorem gh_read_value_unique (h : GhValue Z q A r x) (k : GhValue Z q A r y) :
    x = y := by
  obtain ⟨p,pp,v⟩ := h
  obtain ⟨p',pp',v'⟩ := k
  obtain rfl := kpair_unique_l M Z.1 pp pp'
  exact ob_eval_unique_l J Z v v'

include Z in
theorem gh_sequence_ob (real : Baire_d J ω R) (hs : Oa_seq_d R s) :
    ∃ r, M.mem r R ∧ ∀ p, Ob_d p r → Ob_d p s := by
  obtain ⟨n,hn,fn⟩ := (oa_seq_decode_l Z real.1).mp hs
  obtain ⟨r,hr,read⟩ := rs_code_exists_l Z real hn fn
  refine ⟨r,hr,fun p pr => ?_⟩
  let φ : UnarySchema 3 := ⟨closedₛ ghSeqRead_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [ω,R,r].get i,fun _ => r⟩
  apply ob_closed_l Z p φ ρ (Fin.cases (ob_ordinal_l Z p (real.1.isOrdinal K))
    (Fin.cases (ob_of_od_l Z p (gh_baire_od Z real)) (Fin.cases pr (fun i => i.elim0))))
  intro t
  have law : φ.denote ρ t ↔ GhSeqRead Z ω R r t := by
    exact ghSeqRead_sat_l Z Z.1 (ρ.push t) (.bound 1) (.bound 2) (.bound 3) .newest
  refine law.trans ⟨?_,fun e => e.symm ▸ ⟨hs,read⟩⟩
  rintro ⟨ht,code⟩
  obtain ⟨_,_,ft⟩ := (oa_seq_decode_l Z real.1).mp ht
  exact rs_code_unique_l Z real ft fn code read

include Z in
theorem gh_one_real_parameter (real : Baire_d J ω R) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (lx : La_d S x) :
    ∃ q r, M.IsOrdinal q ∧ M.mem r R ∧ GhValue Z q A r x := by
  obtain ⟨b,valid⟩ := basis_exists Z real
  obtain ⟨B,tag⟩ := gh_tag_exists Z b.w R b.d A
  have op := gh_tagged_constructible Z valid sub seed tag lx
  obtain ⟨n,s,u,nw,fs,pair,defn⟩ := (op_statement_l Z real.1).mp op
  have full : M.IsSetFunctionFromTo J s n R := by
    refine ⟨fs.1,fs.2.1,?_⟩
    intro i hi
    obtain ⟨y,yb,iy⟩ := fs.2.2 i hi
    exact ⟨y,((tag y).mp yb).1,iy⟩
  obtain ⟨r,rr,read⟩ := gh_sequence_ob Z real ((oa_seq_decode_l Z real.1).mpr ⟨n,nw,full⟩)
  obtain ⟨p,ap⟩ := J.total A r
  obtain ⟨oa,or'⟩ := ob_pair_components_l Z p (ob_parameter_l Z p) ap
  have ow := valid.reals.1.isOrdinal K
  have ob := gh_tag_ob Z tag ow (gh_baire_od Z real) (ow.mem valid.digit) oa
  have encoded := ob_trans_l Z (ob_pair_l Z p ob (read p or') pair) defn
  obtain ⟨q,v⟩ := (ob_code_l J Z).mp encoded
  have oq : M.IsOrdinal q := v.elim fun _ a => od_eval_ordinal_l J Z a.1
  exact ⟨q,r,oq,rr,p,ap,v⟩

#print axioms gh_read_value_unique
#print axioms gh_sequence_ob
#print axioms gh_one_real_parameter
end UltimateL.Intro.RankMarker
