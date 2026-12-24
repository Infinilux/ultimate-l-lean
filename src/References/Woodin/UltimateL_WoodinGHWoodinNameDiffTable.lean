import UltimateL_WoodinGHWoodinNameDistinction

/-! The entire table for a bounded family of names is a *single object
of the original HOD[r]*. The original model can define the comparison
using all its reals and its actual name valuations; its parameters
are OD[r] and every table entry is hereditary OD[r]. The labels are
unique because the carrier is the actual quotient on the full reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax BooleanZF FilterZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

set_predicate GhNameDiffTag / ghNameDiffTag_m (w R S B L D a b q) in M using Z,K,Z.1,J :=
  ⟪q ∈ B ∧ ∀ x ∈ R, ∀ F v u, GhWideFilter(w,S,B,L,x,F) → nv_value_sat_l(F,D,a,v) →
    nv_value_sat_l(F,D,b,u) → (q ∈ F ↔ ∃ y ∈ R, ¬ (GhWideCodeRead(w,S,v,y) ↔ GhWideCodeRead(w,S,u,y)))⟫

set_predicate GhNameDiffCell / ghNameDiffCell_m (w R S B L D t) in M using Z,K,Z.1,J :=
  ⟪∃ a ∈ D, ∃ b ∈ D, ∃ q h, kpair0_sat_l(h,a,b) ∧ kpair0_sat_l(t,h,q) ∧ GhNameDiffTag(w,R,S,B,L,D,a,b,q)⟫

set_predicate GhNameDiffTable / ghNameDiffTable_m (w R S B L D T) in M using Z,K,Z.1,J :=
  ⟪∀ t, t ∈ T ↔ GhNameDiffCell(w,R,S,B,L,D,t)⟫

theorem gh_woodin_diff_tag_unique {w R S p B L D a b q r : M.Domain}
    (labels : GhWideTraceLabels Z w S p R B) (reps : GhWideTraceReps Z p B L)
    (ad : M.mem a D) (bd : M.mem b D)
    (qx : GhNameDiffTag Z w R S B L D a b q) (rx : GhNameDiffTag Z w R S B L D a b r) : q=r := by
  apply gh_wide_label_ext Z labels reps qx.1 rx.1
  intro x xr
  obtain ⟨F,flt⟩ := gh_woodin_local_point_filter Z w S B L x
  obtain ⟨A,V,G,er,ev⟩ := nv_eval_exists_l Z F D
  obtain ⟨v,_,av⟩ := ev.function.2.1 a ad
  obtain ⟨u,_,bu⟩ := ev.function.2.1 b bd
  have va : Nv_value_d F D a v := ⟨ad,A,V,G,er,ev,av⟩
  have vb : Nv_value_d F D b u := ⟨bd,A,V,G,er,ev,bu⟩
  have eq := (qx.2 x xr F v u flt va vb).trans (rx.2 x xr F v u flt va vb).symm
  exact ((flt q).trans (and_iff_right qx.1)).symm.trans (eq.trans ((flt r).trans (and_iff_right rx.1)))

theorem gh_woodin_diff_table_hod {w R S p B L D : M.Domain} (real : Baire_d J w R)
    (space : Fseq_space_d J w w S) (hb : Hb_d p B) (hl : Hb_d p L) (hd : Hb_d p D) :
    ∃ T, Hb_d p T ∧ GhNameDiffTable Z w R S B L D T := by
  obtain ⟨P,pp⟩ := ZF.exists_cartesianProduct Z J D D
  obtain ⟨A,ap⟩ := ZF.exists_cartesianProduct Z J P B
  obtainₛ T,sep := ⟪t ∈ A | GhNameDiffCell(w,R,S,B,L,D,t)⟫ using J
  have law : GhNameDiffTable Z w R S B L D T := fun t => (sep t).trans ⟨And.right,fun h => by
    obtain ⟨a,ad,b,bd,q,i,ip,tp,xq⟩ := h
    exact ⟨(ap t).mpr ⟨i,(pp i).mpr ⟨a,ad,b,bd,ip⟩,q,xq.1,tp⟩,a,ad,b,bd,q,i,ip,tp,xq⟩⟩
  let φ : UnarySchema 6 := ⟨closedₛ ghNameDiffTable_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let ρ : Env M 6 := ⟨fun i => [w,R,S,B,L,D].get i,fun _ => p⟩
  have od (a : M.Domain) (h : Hb_d p a) : Ob_d p a := oa_bracket_l.mp (ha_oa_l h)
  have inputs : ∀ i, Ob_d p (ρ.bound i) := Fin.cases (od w (ha_ordinal_l Z false p (real.1.isOrdinal K)))
    (Fin.cases (ob_of_od_l Z p (gh_baire_od Z real)) (Fin.cases (od S (gh_wide_fseq_hod Z real.1 space p))
    (Fin.cases (od B hb) (Fin.cases (od L hl) (Fin.cases (od D hd) (fun j => j.elim0))))))
  have ot := ob_closed_l Z p φ ρ inputs (x:=T) (fun t => by
    have sat : φ.denote ρ t ↔ GhNameDiffTable Z w R S B L D t := by
      simp only [φ,schema_eval,ghNameDiffTable_sat_l Z]; rfl
    exact sat.trans ⟨fun h => Z.1.eq_of_same_members _ _ (fun x => (h x).trans (law x).symm),fun eq => eq.symm ▸ law⟩)
  refine ⟨T,ha_of_members_l Z (oa_bracket_l.mpr ot) (fun t tT => ?_),law⟩
  obtain ⟨a,ad,b,bd,q,i,ip,tp,qt⟩ := (law t).mp tT
  exact ha_kpair_l Z (ha_kpair_l Z (ha_trans_l hd ad) (ha_trans_l hd bd) ip) (ha_trans_l hb qt.1) tp

theorem gh_woodin_name_diff_table {w R S I U p f g : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (space : Fseq_space_d J w w S)
    (ul : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
    (fine : ∀ x, M.mem x R → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (small : ∀ i, M.mem i I → M.CardinalLessOrEqual J i w)
    (ou : Ob_d p U) (idx : Kc_index_d J w f g)
    {B O z L C D : (hb_model_l Z p).Domain}
    (chart : GhWideFibre Z w S p R B.val O.val z.val L.val C.val)
    (supp : Supp_d (hb_model_l Z p) B D) :
    ∃ T : (hb_model_l Z p).Domain, GhNameDiffTable Z w R S B.val L.val D.val T.val ∧
      ∀ a, M.mem a D.val → ∀ b, M.mem b D.val →
        ∃ q, GhNameDiffTag Z w R S B.val L.val D.val a b q ∧
          ∀ q', GhNameDiffTag Z w R S B.val L.val D.val a b q' → q'=q := by
  obtain ⟨T,ht,tab⟩ := gh_woodin_diff_table_hod Z real space B.property L.property D.property
  refine ⟨⟨T,ht⟩,tab,?_⟩
  intro a ad' b bd
  let s : (hb_model_l Z p).Domain := ⟨a,ha_trans_l D.property ad'⟩
  let t : (hb_model_l Z p).Domain := ⟨b,ha_trans_l D.property bd⟩
  obtain ⟨q,qb,rv⟩ := gh_woodin_name_distinction Z real ad dc space ul cc fine small ou idx chart
    (τ:=s) (σ:=t) ⟨D,ad',supp⟩ ⟨D,bd,supp⟩
  have tag : GhNameDiffTag Z w R S B.val L.val D.val a b q := ⟨qb,fun x xr F u v fl fu fv =>
    rv x xr F u v fl ⟨D,ad',supp,fu⟩ ⟨D,bd,supp,fv⟩⟩
  exact ⟨q,tag,fun q' h => gh_woodin_diff_tag_unique Z chart.1 chart.2.1 ad' bd h tag⟩

#print axioms gh_woodin_diff_table_hod
#print axioms gh_woodin_name_diff_table
end UltimateL.Intro.RankMarker
