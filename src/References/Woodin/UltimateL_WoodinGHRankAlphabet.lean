import UltimateL_WoodinGHRankLabels
import YesMetaZFC.SetTheory.KP.Ordinal

/-! # A common ordinal alphabet for all prefix ultrafilters

Collection is applied to the quotient order types, not to choices of
representatives. A partial rank assignment on the actual section is
padded by the fixed letter ω outside its domain before taking its class. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω κ P F I C p s n U A a f g i x l y z : M.Domain}
  (hw : M.IsOmega ω) (wk : M.mem ω κ) (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)

set_predicate GhRange / ghRange_m (ω P κ F s δ) in M using Z, Z.1 :=
  ⟪∃ n ∈ ω, Fn0_d(n,ω,s) ∧ ∃ U D G q, rd_entry0_sat_l(s,U,F) ∧
    Rq_words_d(n,P,D) ∧ rq_ordinal_spec_sat_l(D,κ,U,G,δ,q)⟫

def GhAlphabet (ω P κ F p : M.Domain) : Prop :=
  ∀ s n U, M.mem n ω → Fn0_d n ω s → Rd_entry_d s U F →
    ∃ D G δ q, Rq_words_d n P D ∧ Rq_ordinal_quotient_d Z D κ U G δ q ∧ M.MemberSubset δ p

include hw wk index tab in
theorem gh_alphabet (dc : Dc_d J ω) (ok : M.IsOrdinal κ)
    (rows : ∀ s n U, M.mem n ω → Fn0_d n ω s → Rd_entry_d s U F →
      ∃ X, Rq_words_d n P X ∧ Maximal_d (ℳ := M) X U ∧ Cc_d ω X U) :
    ∃ p, M.IsOrdinal p ∧ GhAlphabet Z ω P κ F p := by
  let φ : BinarySchema 4 := ⟨closedₛ ghRange_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [F,κ,P,ω].get i,fun _ => ω⟩
  have sat s δ : φ.denote ρ s δ ↔ GhRange ω P κ F s δ := by
    simp only [φ,schema_read,ghRange_sat_l Z]
    rfl
  obtain ⟨B,collect⟩ := ZF.collection_exists_d Z φ ρ I (by
    intro s si
    obtain ⟨n,nw,sf⟩ := (index s).mp si
    obtain ⟨U,_,su⟩ := tab.2.1 s si
    obtain ⟨D,ds,ultra,cc⟩ := rows s n U nw (fn0_of_function_l K sf) su
    obtain ⟨G,δ,q,h⟩ := rq_ordinal_quotient_l Z hw dc ok ⟨ω,wk⟩ ultra cc
    exact ⟨δ,(sat s δ).mpr ⟨n,nw,fn0_of_function_l K sf,U,D,G,q,su,ds,(rq_ordinal_spec_l Z).mpr h⟩⟩)
  obtain ⟨p,op,bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) B
  refine ⟨p,op,?_⟩
  intro s n U nw sf su
  obtain ⟨δ,db,h⟩ := collect s ((index s).mpr ⟨n,nw,fn0_function_l K sf⟩)
  obtain ⟨m,_,mf,V,D,G,q,sv,ds,spec⟩ := (sat s δ).mp h
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K mf).2.1
  obtain rfl := (fn0_function_l K tab).1.2 _ _ _ su sv
  have chart := (rq_ordinal_spec_l Z).mp spec
  exact ⟨D,G,δ,q,ds,chart,fun d hd => bound δ db d hd (chart.ordinal.mem hd)⟩

set_predicate GhPad / ghPad_m (ω n P A a f) in M :=
  ⟪∀ v, Fn0_d(n,P,v) → ∀ r, rd_entry0_sat_l(v,r,f) ↔
    (v ∈ A ∧ rd_entry0_sat_l(v,r,a)) ∨ (v ∉ A ∧ GhEqual(r,ω))⟫

set_predicate GhDigit / ghDigit_m (ω P κ F x A a i y) in M using Z, Z.1 :=
  ⟪∃ s U f, Fn0_d(i,ω,s) ∧ s ⊆ x ∧ rd_entry0_sat_l(s,U,F) ∧
    GhPad(ω,i,P,A,a,f) ∧ GhLabel(i,P,κ,U,f,y)⟫

variable (alpha : GhAlphabet Z ω P κ F p) (xf : Fn0_d l ω x) (lw : M.MemberSubset l ω)

include wk alpha in
theorem gh_digit_exists (af : Fn0_d A κ a) (iw : M.mem i ω)
    (sf : Fn0_d i ω s) (sx : M.MemberSubset s x) (su : Rd_entry_d s U F) :
    ∃ y, M.mem y p ∧ GhDigit (M := M) ω P κ F x A a i y := by
  obtain ⟨D,G,δ,q,ds,chart,bound⟩ := alpha s i U iw sf su
  obtainₛ (point) f,ff,read := ⟪v ∈ D ↦ r ∈ κ |
    (v ∈ A ∧ rd_entry0_sat_l(v,r,a)) ∨ (v ∉ A ∧ GhEqual(r,ω))⟫ using J
  case value =>
    intro v _
    by_cases va : M.mem v A
    · obtain ⟨r,rk,vr⟩ := af.2.1 v va
      exact ⟨r,rk,.inl ⟨va,vr⟩,fun t h => (fn0_function_l K af).1.2 _ _ _ vr
        (h.resolve_right (fun h => h.1 va)).2⟩
    · exact ⟨ω,wk,.inr ⟨va,rfl⟩,fun _ h => (h.resolve_left (fun h => va h.1)).2.symm⟩
  obtain ⟨y,yd,fy⟩ := chart.function.2.2 f ((chart.space f).mpr ff)
  exact ⟨y,bound y yd,s,U,f,sf,sx,su,fun v vf r => (read v r).trans
    ⟨And.right,fun h => ⟨(ds v).mpr vf,h⟩⟩,(gh_label_read Z ds chart).mpr fy⟩

include tab alpha xf in
theorem gh_digit_unique (iw : M.mem i ω) (left : GhDigit (M := M) ω P κ F x A a i y)
    (right : GhDigit (M := M) ω P κ F x A a i z) : y = z := by
  obtain ⟨u,U,f,uf,ux,uU,pf,fy⟩ := left
  obtain ⟨v,V,g,vf,vx,vV,pg,gz⟩ := right
  obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K uf) (fn0_function_l K xf).1).mpr ux).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K vf) (fn0_function_l K xf).1).mpr vx)
  obtain rfl := (fn0_function_l K tab).1.2 _ _ _ uU vV
  obtain ⟨D,G,δ,q,ds,chart,_⟩ := alpha u i U iw uf uU
  have fq := (gh_label_read Z ds chart).mp fy
  have gq := (gh_label_read Z ds chart).mp gz
  have ff := (chart.space f).mp (chart.function.input_mem_of_pairMember fq)
  have gf := (chart.space g).mp (chart.function.input_mem_of_pairMember gq)
  obtain rfl := ff.1.1.eq_of_pairMember_iff Z.1 gf.1.1 (by
    intro v b
    constructor
    · intro vb
      have w := (ds v).mp (ff.input_mem_of_pairMember vb)
      exact (pg v w b).mpr ((pf v w b).mp vb)
    · intro vb
      have w := (ds v).mp (gf.input_mem_of_pairMember vb)
      exact (pf v w b).mpr ((pg v w b).mp vb))
  exact chart.function.1.2 _ _ _ fq gq

include wk alpha index tab xf lw in
theorem gh_encode_word (ol : M.IsOrdinal l) (af : Fn0_d A κ a) :
    ∃ t, Fn0_d l p t ∧ ∀ i y, Rd_entry_d i y t ↔ M.mem i l ∧ GhDigit (M := M) ω P κ F x A a i y := by
  obtainₛ (point) t,tf,read := ⟪i ∈ l ↦ y ∈ p | GhDigit(ω,P,κ,F,x,A,a,i,y)⟫ using J
  case value =>
    intro i il
    obtainₛ s,sc := ⟪x ↾ i⟫ using J
    have sf := sc.isSetFunctionFromTo (fn0_function_l K xf) (ol.transitive i il)
    obtain ⟨U,_,su⟩ := tab.2.1 s ((index s).mpr ⟨i,lw i il,sf⟩)
    obtain ⟨y,yp,h⟩ := gh_digit_exists Z wk alpha af (lw i il) (fn0_of_function_l K sf)
      ((ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sc) su
    exact ⟨y,yp,h,fun _ => gh_digit_unique Z tab alpha xf (lw i il) h⟩
  exact ⟨t,fn0_of_function_l K tf,read⟩

#print axioms gh_alphabet
#print axioms gh_digit_exists
#print axioms gh_digit_unique
#print axioms gh_encode_word
end UltimateL.Intro.RankMarker
