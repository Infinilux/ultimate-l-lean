import UltimateL_WoodinGHWoodinFullNameCode
import UltimateL_WoodinGHWoodinGroundedMark
import UltimateL_WoodinGHWoodinProjectionLaw

/-! One ground Boolean condition detects whether two arbitrary ground
names, evaluated at the actual point filter, denote wide codes with
different readings anywhere in the entire original Baire space. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive Pmax BooleanZF FilterZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

private set_predicate GhMarkDifference / ghMarkDifference_m (G a b) in M := ⟪¬ (a ∈ G ↔ b ∈ G)⟫
private noncomputable def ghDiffFormula : Formula 1 3 := ghMarkDifference_m (.bound 0) (.bound 1) (.bound 2)

theorem gh_woodin_symmetric_difference {w R S p c d : M.Domain} (real : Baire_d J w R)
    (space : Fseq_space_d J w w S) {B O z L C : (hb_model_l Z p).Domain}
    (chart : GhWideFibre Z w S p R B.val O.val z.val L.val C.val)
    (hc : Hb_d p c) (vc : GhWideCode Z w S c) (hd : Hb_d p d) (vd : GhWideCode Z w S d) :
    ∃ s, Hb_d p s ∧ GhWideCode Z w S s ∧ ∀ x, M.mem x R →
      (GhWideCodeRead Z w S s x ↔ ¬(GhWideCodeRead Z w S c x ↔ GhWideCodeRead Z w S d x)) := by
  let H := hb_model_l Z p
  let V := hb_model_zf_l Z p
  let e := rowMap Z p
  obtain ⟨a,ab,ca⟩ := gh_wide_class_of_valid_code Z chart.1 chart.2.1 hc vc
  obtain ⟨b,bb,cb⟩ := gh_wide_class_of_valid_code Z chart.1 chart.2.1 hd vd
  let a' : H.Domain := ⟨a,ha_trans_l B.property ab⟩
  let b' : H.Domain := ⟨b,ha_trans_l B.property bb⟩
  obtain ⟨ba,_,points⟩ := gh_wide_fibre_sound Z real.1 space (gh_wide_fseq_hod Z real.1 space p)
    (ob_of_od_l Z p (gh_baire_od Z real)) (B:=B) (O:=O) (z:=z) (L:=L) (C:=C) chart
  have ord := cond_order_l H V.1 (KP.exists_pair (ZF.modelsKP V)) ba.toBoolean_d
  let args : Fin 2 → H.Domain := fun j => [a',b'].get j
  obtain ⟨q,qB,hg⟩ := marked_boolean_value V ba ghDiffFormula (ghMarkDifference_m_freeClosed _ _ _ rfl rfl rfl) args
  obtain ⟨_,s,_,_,hs,valid,_,law⟩ := gh_wide_label_read Z chart.1 chart.2.1 qB
  refine ⟨s,hs,valid,?_⟩
  intro x xr
  obtain ⟨F,ft⟩ := gh_woodin_local_point_filter Z w S B.val L.val x
  have eq : (fun u : H.Domain => H.mem u B ∧ GhWideAt Z w S L.val u.val x) =
      (fun u : H.Domain => M.mem (e.map u) F) := funext fun u => propext (ft u.val).symm
  have gen := eq ▸ points x xr
  have sub : M.MemberSubset F (e.map B) := fun u h => ((ft u).mp h).1
  obtain ⟨j,k,Y,kY,ag,sem⟩ := gh_grounded_marked_env Z V e ord sub gen
  let E := extension_l H V B O z (fun u => M.mem (e.map u) F)
  let ρ : Env E 3 := ⟨Fin.cases Y (fun i => j.map (args i)),fun _ => j.map B⟩
  have hb u : E.mem (j.map u) Y ↔ M.mem (e.map u) F := by
    apply k.mem.symm.trans
    rw [ag,kY]
  have qeq := (ft q.val).trans ((and_iff_right qB).trans (law x))
  apply qeq.symm.trans ((hg _ gen).trans ((sem _ args).trans ?_))
  have read : Formula.satisfies ρ ghDiffFormula ↔ ¬(E.mem (j.map a') Y ↔ E.mem (j.map b') Y) :=
    ghMarkDifference_sat_l ρ (.bound 0) (.bound 1) (.bound 2)
  exact read.trans (not_congr (iff_congr ((hb a').trans ((ft a).trans ((and_iff_right ab).trans (ca x xr))))
    ((hb b').trans ((ft b).trans ((and_iff_right bb).trans (cb x xr))))))

theorem gh_woodin_name_distinction {w R S I U p f g : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (space : Fseq_space_d J w w S)
    (ul : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
    (fine : ∀ x, M.mem x R → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (small : ∀ i, M.mem i I → M.CardinalLessOrEqual J i w)
    (ou : Ob_d p U) (idx : Kc_index_d J w f g)
    {B O z L C : (hb_model_l Z p).Domain}
    (chart : GhWideFibre Z w S p R B.val O.val z.val L.val C.val)
    {τ σ : (hb_model_l Z p).Domain} (nt : Name_d (hb_model_l Z p) B τ) (ns : Name_d (hb_model_l Z p) B σ) :
    ∃ q, M.mem q B.val ∧ ∀ x, M.mem x R → ∀ F a b, GhWideFilter Z w S B.val L.val x F →
      GhLarsonFibreValue (rowMap Z p) B τ F a → GhLarsonFibreValue (rowMap Z p) B σ F b →
      (M.mem q F ↔ ∃ y, M.mem y R ∧ ¬(GhWideCodeRead Z w S a y ↔ GhWideCodeRead Z w S b y)) := by
  obtain ⟨t,ht,vt,tread⟩ := gh_woodin_full_name_code Z real space idx chart nt
  obtain ⟨s,hs,vs,sread⟩ := gh_woodin_full_name_code Z real space idx chart ns
  obtain ⟨d,hd,vd,diff⟩ := gh_woodin_symmetric_difference Z real space chart ht vt hs vs
  obtain ⟨v,hv,ok,read⟩ := gh_woodin_projection Z real ad dc space ul cc fine small ou idx hd vd
  obtain ⟨q,qb,qread⟩ := gh_wide_class_of_valid_code Z chart.1 chart.2.1 hv ok
  refine ⟨q,qb,?_⟩
  intro x xr F a b filter va vb
  have xf := fn0_of_function_l K ((real.2 x).mp xr)
  apply ((filter q).trans ((and_iff_right qb).trans ((qread x xr).trans (read x xr)))).trans
  constructor
  · rintro ⟨y,k,yr,kr,pair,h⟩
    have yf := fn0_of_function_l K ((real.2 y).mp yr)
    exact ⟨y,yr,(not_congr (iff_congr (tread x y k xf yf pair F a filter va)
      (sread x y k xf yf pair F b filter vb))).mp ((diff k kr).mp h)⟩
  · rintro ⟨y,yr,no⟩
    have yf := fn0_of_function_l K ((real.2 y).mp yr)
    obtain ⟨k,pair⟩ := gh_codePair_exists Z real.1 idx xf yf
    have kr := (real.2 k).mpr (fn0_function_l K pair.1)
    exact ⟨y,k,yr,kr,pair,(diff k kr).mpr ((not_congr (iff_congr
      (tread x y k xf yf pair F a filter va) (sread x y k xf yf pair F b filter vb))).mpr no)⟩

#print axioms gh_woodin_symmetric_difference
#print axioms gh_woodin_name_distinction
end UltimateL.Intro.RankMarker
